// Independent fan subdivision and cycle search. Reuse the main programs' single-cell
// geometry and lower envelopes. No use of their root or graph, Packed,
// Sample, symmetry table, half-state enumeration, driver, or filters.
#include <bits/stdc++.h>
#include "links.h"
using namespace std;
using namespace mix;
using U=unsigned;
using Bits=uint64_t;
constexpr int inf=1000000000;
int N0,H0,Q0,attack;
long long scores=0,trans=0;
struct Region {int i,j,u,v,t; U labels;}; // gap index t in shifted grid
struct Option {
  int row,label;
  Costs c;
  Bits live[2];
};
// local corners enumerated in doubled units by their defining relations
struct Corner{int x,y,z,w,e,a,b;};
struct Corners{
 vector<Corner> list;
 Bits all=0;
 Corners(int d){
  for(int x=0;x<=2;x++)for(int y=0;y<=2;y++)for(int g=0;g<=2;g++){
    int h=2*d+x+y-g;
    if(h<0||h%2)continue;
    if(h>0&&((x|y|g)&1)) continue;
    for(int z=0;z<=1;z++)for(int w=0;w<=1;w++){
      int a=(g/2)+(x/2)*2+z*4+(y/2)*8+w*16;
      int b=((g+1)/2)+((x+1)/2)*2+z*4+((y+1)/2)*8+w*16;
      list.push_back({x,y,z,w,h/2,a,b});
    }
  }
  assert(list.size()<=44);
  all=(Bits(1)<<list.size())-1;
 }
};
struct Node {int w,z,m,r;};
struct Edge {int a,b,g,c,on,rest=inf;};
struct Move {int j,f,b,c,on,id;};
struct Minima{int any=inf,hit=inf;};
struct Walks {
 int n,h,divi,end,q;
 vector<Node> V;
 vector<Edge> E;
 vector<vector<Move>> out;
 vector<int> ids;
 // Open addressing on canonically sorted endpoints, integral loss, activity.
 vector<int> tab;
 Walks(int N,int H,int d,int s,int Q):n(N),h(H),divi(d),end(s),q(Q),
 ids((n+1)*(2*h+1)*4,-1),tab(65536,-1){}
 int get(int w,int z,int m){
   z=(z<0?-1:1)*((abs(z)+divi/2)/divi);
   int a=(w*(2*h+1)+h+z)*4+m;
   if(ids[a]<0){
     int f=(m&1)*2+m/2,b=(w*(2*h+1)+h-z)*4+f;
     assert(ids[b]<0);
     ids[a]=V.size();
     ids[b]=ids[a]+(a!=b);
     V.push_back({w,z,m,ids[b]});
     if(a!=b)V.push_back({w,-z,f,ids[a]});
   }
   return ids[a];
 }
 int& findslot(int a,int b,int g,int hit){
   Bits val=(Bits(a)<<40)+(Bits(b)<<16)+2*g+hit;
   val=(val^(val>>30))*0xbf58476d1ce4e5b9ULL;
   val=(val^(val>>27))*0x94d049bb133111ebULL;
   size_t mask=tab.size()-1;
   for(size_t i=(val^(val>>31))&mask;;i=(i+1)&mask){
     int j=tab[i];
     if(j<0 || (E[j].a==a&&E[j].b==b&&E[j].g==g&&E[j].on==hit))return tab[i];
   }
 }
 template<bool create>
 void scan(const vector<Region>& rows,vector<Option>& opts,const vector<Corners>& lut){
   for(auto& o:opts){
     Bits mask=o.live[end];
     if(!mask)continue;
     auto& r=rows[o.row];
     auto& all=lut.at(r.i+r.j+1-r.t).list;
     while(mask){
       int k=countr_zero(mask);
       mask&=mask-1;
       auto& u=all[k];
       int a=get(2*r.i+u.x,r.u+u.z,(o.label%16)/4);
       int b=get(2*r.j+u.y,r.v+u.w,o.label%4);
       if(a>b)swap(a,b);
       int x=V[a].r,y=V[b].r;
       if(x>y)swap(x,y);
       if(tie(x,y)<tie(a,b)){a=x;b=y;}
       int c=(o.c[32*end+u.a]+o.c[32*end+u.b])>>1;
       int on=o.label!=16;
       int& idx=findslot(a,b,u.e,on);
       if constexpr(create){
         if(idx>=0)E[idx].c=min(E[idx].c,c);
         else{
           idx=E.size();
           E.push_back({a,b,u.e,c,on});
           if(E.size()*2>=tab.size()){
             tab.assign(tab.size()*2,-1);
             for(int p=0;p<(int)E.size();p++){
               auto &v=E[p];
               findslot(v.a,v.b,v.g,v.on)=p;
             }
           }
         }
       }else{
         assert(idx>=0);
         if(c+E[idx].rest>0)o.live[end]&=~(Bits(1)<<k);
       }
     }
   }
 }
 int low=INT_MAX,high=INT_MIN;
 void link(){
   out.resize(V.size());
   for(int i=0;i<(int)E.size();i++){
     auto& e=E[i];
     assert(abs(e.c)<150000000);
     int a=e.a,b=e.b,x=V[a].r,y=V[b].r;
     // Charge a directed step floor(I_src/2)+ceil(I_dst/2)-loss.
     auto add=[&](int s,int t){
       int l=V[s].w/2+(V[t].w+1)/2-e.g;
       int r=V[t].w/2+(V[s].w+1)/2-e.g;
       low=min(low,min(l,r));high=max(high,max(l,r));
       out[s].push_back({t,l,r,e.c,e.on,i});
       if(s!=t)out[t].push_back({s,r,l,e.c,e.on,i});
     };
     add(a,b);
     if(!((a==x&&b==y)||(a==y&&b==x)))add(x,y);
   }
   for(auto& row:out)for(auto& e:row){e.f-=low;e.b-=low;}
 }
 // Exact four-cycles. For each start s compute the best directed
 // s->a->t at each resource sum, then t->b->s, testing both its arcs.
 void four(){
   int width=1+2*(high-low),target=2*n-q-4*low;
   vector<Minima> pairs(V.size()*width);
   vector<int> when(pairs.size(),-1);
   for(int s=0;s<(int)V.size();s++)if(s<=V[s].r){
     for(auto a:out[s])for(auto b:out[a.j]){
       int i=b.j*width+a.f+b.f;
       if(when[i]!=s){when[i]=s;pairs[i]={};}
       int v=a.c+b.c;
       pairs[i].any=min(pairs[i].any,v);
       if(a.on||b.on)pairs[i].hit=min(pairs[i].hit,v);
     }
     for(auto a:out[s])for(auto b:out[a.j]){
       int need=target-a.b-b.b;
       if(need<0||need>=width)continue;
       int i=b.j*width+need;
       if(when[i]!=s)continue;
       int v=(a.on||b.on)?pairs[i].any:pairs[i].hit;
       if(v==inf)continue;
       E[b.id].rest=min(E[b.id].rest,v+a.c);
       E[a.id].rest=min(E[a.id].rest,v+b.c);
     }
   }
 }
 struct Table {
   int w;
   vector<int> m,lb,ub;
   Table(int n,int width):w(width),m(size_t(n)*2*w),lb(n),ub(n){}
   int* ptr(int i){return m.data()+size_t(2*w)*i;}
   void clear(){
     fill(m.begin(),m.end(),inf);
     fill(lb.begin(),lb.end(),w);fill(ub.begin(),ub.end(),-1);
   }
   void add(int i,int x,int y){
     assert(0<=x&&x<=y&&y<w);
     lb[i]=min(lb[i],x);ub[i]=max(ub[i],y);
   }
 };
 // Relax just the join at the start of two paths. The second path
 // runs backwards with the reverse charge. No width corrections.
 void six(){
   int count=V.size(),width=3*(high-low)+1,target=2*n-6*low;
   Table p(count,width),r(count,width),temp(count,width);
   vector<int> order(count); iota(order.begin(),order.end(),0);
   sort(order.begin(),order.end(),[&](int i,int j){
     auto a=V[i],b=V[j];return tie(a.m,a.z,a.w)<tie(b.m,b.z,b.w);
   });
   int ng=divi>4?10:divi>2?28:divi>1?66:256;
   ng=max(1,int(min<long long>(ng,300000000LL/(width*max(1LL,(long long)E.size())))));
   int pack=(count+ng-1)/ng;
   auto advance=[&](Table& a,Table& b,bool rev){
     b.clear();
     for(int i=0;i<count;i++){
       int xl=a.lb[i],xh=a.ub[i];if(xl>xh)continue;
       int* x=a.ptr(i)+xl;
       for(auto e:out[i]){
         int d=rev?e.b:e.f;
         b.add(e.j,xl+d,xh+d);
         int *y=b.ptr(e.j)+xl+d;
         int *z=x+(e.on?0:width);
         for(int l=0;l<=xh-xl;l++){
           y[l]=min(y[l],x[l]+e.c);
           y[width+l]=min(y[width+l],z[l]+e.c);
         }
       }
     }
   };
   for(int a=0,b;a<count;a=b){
     b=a+1;while(b<count&&b<a+pack&&V[order[b]].m==V[order[a]].m)b++;
     temp.clear();
     for(int k=a;k<b;k++){
       temp.add(order[k],0,0);temp.ptr(order[k])[0]=0;
     }
     advance(temp,p,false);
     advance(temp,r,true);
     advance(p,temp,false);
     advance(r,p,true);
     advance(p,r,true);
     for(auto& e:E){
       int i=e.a,j=e.b;
       int need=target-(V[i].w/2+(V[j].w+1)/2-e.g-low);
       int lo=max(temp.lb[i],need-r.ub[j]),hi=min(temp.ub[i],need-r.lb[j]);
       if(lo>hi)continue;
       const int *x=temp.ptr(i),*y=r.ptr(j);
       int best=e.rest;
       if(e.on){
         for(int k=lo;k<=hi;k++)best=min(best,x[k]+y[need-k]);
       }else{
         for(int k=lo;k<=hi;k++)best=min(best,min(x[k+width]+y[need-k],x[k]+y[need-k+width]));
       }
       e.rest=best;
     }
   }
 }
 void filter(const vector<Region>& rows,vector<Option>& opts,const vector<Corners>& lut){
   scan<true>(rows,opts,lut);
   if(E.empty())return;
   link();
   if(DEG==4)four();else six();
   scan<false>(rows,opts,lut);
 }
};
U flags[17];
using BoxList=vector<Region>;
Z heightBound;
bool search(I axis,int n,int h,int depth,const BoxList* prev,int angle,int height){
 assert(depth<18&&n<=8192&&h<=2048);
 Mesh mesh(n,h,axis);
 if(!prev)heightBound=mesh.zlim;
 assert(mesh.zlim<=heightBound);
 mesh.zlim=heightBound;
 int Q=Q0*(n/N0);
 vector<Corners> lut;
 for(int e=0;e<=n+Q+2;e++)lut.emplace_back(e-1);
 vector<Option> opts;
 BoxList rows;
 auto check=[&](Region r){
    int e=r.i+r.j+1-r.t;
    if(e<0 || r.t<0 || r.t+1+Q/4<abs(r.i-r.j)-1)return;
    Wedge w;
    if(!mesh.step(Cell({r.i,r.u},{r.j,r.v},e,r.labels),w))return;
    U allow=0;
    for(U l=r.labels;l;l&=l-1)allow|=flags[countr_zero(l)];
#if DEG==6
    if(w.flat)allow&=1;
#endif
    if(!allow)return;
    Matrix costs;
    w.lower(allow,costs);
    int j=rows.size();
    rows.push_back(r);rows.back().labels=0;
    scores++;
    Bits live=lut.at(e).all;
    for(int k=0;k<17;k++)if(allow&flags[k]){
       for(auto& val:costs[k]){
         if(attack&&k!=16)val-=attack;
         assert(abs(val)<150000000);
       }
       opts.push_back({j,k,costs[k],{live,live}});
       trans++;
    }
 };
 if(!prev){
    if(Q)assert(3*mesh.hlim+fracpi(Q,8*n).h<PI&&fracpi(Q,4*n).h<rat(19,100));
    for(int i=0;i<n/2;i++)for(int j=i;j<n/2;j++)
     for(int x=-h;x<h;x++)for(int y=-h;y<h;y++){
       // For equal widths either order is harmless. Simultaneous
       // negation of the heights interchanges the two bits.
       if(x+y+1<0||!mesh.possible({i,x})||!mesh.possible({j,y}))continue;
       for(int t=max(0,j-i-2-Q/4);t<=i+j+1;t++)
         check({i,j,x,y,t,131071u});
     }
 }else{
   for(auto r:*prev)for(int x=r.u*height;x<(r.u+1)*height;x++)
    for(int y=r.v*height;y<(r.v+1)*height;y++)
     for(int i=r.i*angle;i<(r.i+1)*angle;i++)
      for(int j=r.j*angle;j<(r.j+1)*angle;j++)
       for(int t=r.t*angle;t<(r.t+1)*angle;t++)check({i,j,x,y,t,r.labels});
 }
 printf("depth %d n %d h %d wedges %zu opts %zu",depth,n,h,rows.size(),opts.size());fflush(stdout);
 vector<int> passes=DEG==4?vector<int>{6,3,2,1}:vector<int>{6,3,2,1};
 for(int d:passes){
    if(opts.empty()||(d==1&&depth<=1))break;
    for(int e=0;e<2;e++)Walks(n,h,d,e,Q).filter(rows,opts,lut);
    erase_if(opts,[](auto& a){return (a.live[0]|a.live[1])==0;});
    printf(" -> %zu",opts.size());fflush(stdout);
 }
 printf(" CPU %.3f\n",elapsed());fflush(stdout);
 if(opts.empty())return true;
 if(attack){puts("unresolved at root (penalty control)");return false;}
 for(auto& o:opts)rows[o.row].labels|=1u<<o.label;
 size_t left=opts.size();
 vector<Option>().swap(opts);
 erase_if(rows,[](auto &r){return !r.labels;}); rows.shrink_to_fit();
 if((n>=4*N0&&axis.h-axis.l>rat(4,1000))||
    (n>=8*N0&&axis.h-axis.l>rat(12,10000))||
    (left>=170000&&n>=2*N0&&axis.h-axis.l>rat(2,1000))){
   Z mid=(axis.l+axis.h)/2;
   return search({axis.l,mid},n,h,depth+1,&rows,1,1)&&search({mid,axis.h},n,h,depth+1,&rows,1,1);
 }
 int f=2,g=2;
 if(!depth || left>70000){if(!depth || h*5<n)f=1;else g=1;}
 return search(axis,n*f,h*g,depth+1,&rows,f,g);
}
int main(int argc,char** argv){
 assert(argc==7);
 startup();
 int l=stoi(argv[1]),r=stoi(argv[2]);
 N0=stoi(argv[3]);H0=stoi(argv[4]);Q0=stoi(argv[5]);attack=stoi(argv[6]);
 assert(l<r && N0%2==0);
#if SHIFTED
 baseN=N0;baseQ=Q0;
#else
 assert(Q0==0);
#endif
 for(int i=0;i<32;i++){
   int a=((i>>1)&1)+2*((i>>4)&1),b=((i>>3)&1)+2*((i>>2)&1);
   int j=i?4*a+b:16;
   assert(marks[2*i].link==j);
   flags[j]|=1u<<i;
 }
 printf("degree %d axis %d %d initial %d %d Q %d penalty %d\n",DEG,l,r,N0,H0,Q0,attack);
 bool ok=search({rat(l,1000000),rup(r,1000000)},N0,H0,0,nullptr,1,1);
 printf("%s axis %d %d scored %lld options %lld sec %.3f\n",ok?"PASS":"FAIL",l,r,scores,trans,elapsed());
 return !ok;
}
