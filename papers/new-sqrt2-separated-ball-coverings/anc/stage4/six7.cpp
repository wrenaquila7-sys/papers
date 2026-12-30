// Independent fan subdivision and cycle search. Reuse the main programs' single-cell
// geometry and lower envelopes. No use of their root or graph, Packed,
// Sample, symmetry table, half-state enumeration, driver, or return test. Reuses the local filters.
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
  struct Values {
    int base[2],step[2];
    uint16_t code[64];
    Values(const Costs &costs){
      for(int k=0;k<2;k++){
        auto it=costs.begin()+32*k;
        auto [l,h]=minmax_element(it,it+32);
        base[k]=*l;
        step[k]=max(1,(*h-*l+65534)/65535);
        for(int i=32*k;i<32*k+32;i++){
           int m=(costs[i]-*l)/step[k];
           assert(m>=0 && m<=65535 && *l+m*step[k]<=costs[i]);
           code[i]=m;
        }
      }
    }
    int operator[](int i)const{return base[i/32]+step[i/32]*code[i];}
  } c;
  Bits live[2];
};
// Fixed-size blocks avoid copying the entire population during growth.
// A pass only deletes options, so compaction never overwrites unread input.
struct Options{
  static const size_t B=32768;
  vector<vector<Option>> blocks;
  size_t count=0;
  size_t size()const{return count;}
  bool empty()const{return count==0;}
  Option& operator[](size_t i){return blocks[i/B][i%B];}
  void push_back(const Option& x){
    if(count%B==0)blocks.emplace_back().reserve(B);
    blocks.back().push_back(x); count++;
  }
  void thin(){
    size_t k=0;
    for(size_t i=0;i<count;i++){
      Option &o=(*this)[i];
      if(o.live[0]|o.live[1]){
         if(k!=i)(*this)[k]=o;
         k++;
      }
    }
    blocks.resize((k+B-1)/B);
    if(k%B)blocks.back().erase(blocks.back().begin()+k%B,blocks.back().end());
    count=k;
  }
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
struct Arc {int i,j;short d,on;int c,id;};
struct Minima{int any=inf,hit=inf;};
struct Walks {
 int n,h,divi,end,q;
 vector<Node> V;
 vector<Edge> E;
 vector<Arc> directed;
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
 void scan(const vector<Region>& rows,Options& opts,const vector<Corners>& lut){
   for(size_t ix=0;ix<opts.size();ix++){
     auto& o=opts[ix];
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
 // From each unoriented reflection orbit make the actual ordered
 // steps directly in source order. Parity related to the step direction
 // is retained in the integer charge. The low bit of id records orientation.
 void link(){
   vector<int> count(V.size());
   assert(E.size()<INT_MAX/4);
   auto enumerate=[&](auto emit){
     for(int ix=0;ix<(int)E.size();ix++){
       auto& e=E[ix];
       assert(abs(e.c)<150000000);
       int i=e.a,j=e.b,u=V[i].r,v=V[j].r;
       bool symmetric=(u==j);
       auto put=[&](int s,int t,int direction){
          int cost=V[s].w/2+(V[t].w+1)/2-e.g;
          assert(e.on || (!V[s].m&&!V[t].m));
          emit(s,t,cost,e.c,e.on,ix*2+direction);
       };
       put(i,j,0);
       if(i!=j)put(j,i,symmetric?0:1);
       if(!(i==u&&j==v)&&!symmetric){
          put(u,v,0);
          if(u!=v)put(v,u,1);
       }
     }
   };
   enumerate([&](int i,int,int d,int,int,int){
      ++count[i];low=min(low,d);high=max(high,d);
   });
   assert(high-low<=SHRT_MAX);
   int sum=0;
   for(int& x:count){int k=x;x=sum;sum+=k;}
   directed.resize(sum);
   enumerate([&](int i,int j,int d,int c,int on,int id){
      directed[count[i]++]={i,j,short(d-low),short(on),c,id};
   });
 }
 // Directed charge differs from reverse by par(target)-par(source).
 // A leg from k to j and a second leg from k to j, one to be run
 // backwards, must therefore use target+par(j)-par(k) between them.
 struct Array{
   int w;
   vector<int> a,L,R,used;
   Array(int n,int len):w(len),a(size_t(len)*2*n,inf),L(n,w),R(n,-1){}
   int *operator[](int i){return a.data()+size_t(i)*2*w;}
   void clear(){
     for(int i:used){
       int *p=(*this)[i];fill_n(p+L[i],R[i]-L[i]+1,inf);
       fill_n(p+w+L[i],R[i]-L[i]+1,inf);
       L[i]=w;R[i]=-1;
     }
     used.clear();
   }
   void widen(int i,int lo,int hi){
     assert(0<=lo&&lo<=hi&&hi<w);
     if(R[i]<0)used.push_back(i);
     L[i]=min(L[i],lo);R[i]=max(R[i],hi);
   }
 };

 static int plus32(int a,int b){return int(U(a)+U(b));}
 struct Legs{
   int target;
   const vector<Node>& v;
   const vector<Arc>& a;
   Array f1,f2,f3,g3,g2;
   vector<array<int,3>> best;
   using Lists=array<vector<int>,3>;
   vector<int> order;
   int leaf;
   Legs(Walks& obj,int stride,int step):target(2*obj.n-6*obj.low),v(obj.V),a(obj.directed),
     f1(v.size(),stride+2),f2(v.size(),2*stride+2),f3(v.size(),3*stride+2),
     g3(v.size(),3*stride+2),g2(v.size(),2*stride+2),
     best(2*obj.E.size(),array<int,3>{inf,inf,inf}),leaf(step){
       int prev=-1;
       for(auto& e:a)if(e.i!=prev){
          prev=e.i;
          if(v[e.i].z>=0)order.push_back(e.i);
       }
       // Balanced division of sources, first by spoke mark, then spatially.
       sort(order.begin(),order.end(),[&](int i,int j){return tie(v[i].m,i)<tie(v[j].m,j);});
   }
   // An unmarked arc necessarily has mark zero at both ends. At a
   // nonzero end no step can need the previous hit-only column.
   void extend(Array& p,Array& t,const vector<int>& ids){
     t.clear();
     int pw=p.w,tw=t.w;
     for(int index:ids){
       auto [i,j,charge,on,c,id]=a[index];
       int d=charge;
       int l=p.L[i],r=p.R[i];
       if(l>r)continue;
       t.widen(j,l+d,r+d);
       int *__restrict__ y=t[j]+l+d;
       const int *x=p[i]+l;
       int nk=r-l+1;
       for(int k=0;k<nk;k++)y[k]=min(y[k],plus32(x[k],c));
       if(v[j].m==0){
         int *z=y+tw;
         const int *w=x+(on?0:pw);
         for(int k=0;k<nk;k++)z[k]=min(z[k],plus32(w[k],c));
       }
     }
   }
   void complement(int offset){
     g3.clear();
     int w=f3.w;
     for(int i:f3.used){
       int u=target-offset+(v[i].w&1);
       int l=max(0,u-f3.R[i]),r=min(w-1,u-f3.L[i]);
       if(l>r)continue;
       g3.widen(i,l,r);
       for(int m:{0,w}){
         if(m&&v[i].m)continue;
         int *x=f3[i]+m,*y=g3[i]+m;
         for(int t=l;t<=r;t++)y[t]=x[u-t];
       }
     }
   }
   // Back-propagate only on prefixes passing a necessary condition.
   // Third and second edge positions have separate tables. The first
   // follows by looking up the suffix at the single resource of its arc.
   template<int pos>
   void close(Array& p,Array& r,Array& t,const vector<int>& ids,vector<int>* keep){
     t.clear();
     int pw=p.w,rw=r.w;
     for(int index:ids){
       auto [i,j,charge,on,c,id]=a[index];
       int d=charge;
       int l=max(p.L[i],r.L[j]-d),h=min(p.R[i],r.R[j]-d);
       if(l>h)continue;
       int kmax=h-l;
       const int *x=p[i]+l,*y=r[j]+l+d;
       int b=inf;
       if(on){
         for(int k=0;k<=kmax;k++)b=min(b,plus32(x[k],y[k]));
       }else{
         const int *x1=x+pw,*y1=y+rw;
         for(int k=0;k<=kmax;k++)b=min(b,min(plus32(x[k],y1[k]),plus32(x1[k],y[k])));
       }
       if(b>-c)continue;
       if(keep)keep->push_back(index);
       else best[id][pos]=min(best[id][pos],b);
       t.widen(i,l,h);
       int *__restrict__ z=t[i]+l;
       for(int k=0;k<=kmax;k++)z[k]=min(z[k],plus32(y[k],c));
       if(!v[i].m){
         const int *u=y+(on?0:rw);
         int *z1=z+t.w;
         for(int k=0;k<=kmax;k++)z1[k]=min(z1[k],plus32(u[k],c));
       }
     }
   }
   void visit(int lo,int hi,int levels,const Lists& ids){
     if(lo>=hi||ids[0].empty())return;
     int split=(hi-lo>leaf&&levels>0);
     // For reverse paths include the *actual* start parity in
     // the initial charge. Homogeneous sources only need one prefix DP.
     int p0=1,p1=0;
     for(int r=lo;r<hi;r++){
        int s=order[r];p0=min(p0,v[s].w&1);p1=max(p1,v[s].w&1);
     }
     auto prepare=[&](bool rev){
       f1.clear();
       for(int index:ids[0]){
          auto [i,j,charge,on,c,id]=a[index];
       int d=charge;
          int *x=f1[j];
          if(rev)d+=v[i].w&1;
          f1.widen(j,d,d);
          x[d]=min(x[d],c);
          if(on)x[d+f1.w]=min(x[d+f1.w],c);
       }
       extend(f1,f2,ids[1]);
     };
     prepare(p0!=p1);
     extend(f2,f3,ids[2]);
     complement(p0==p1?p0:0);
     if(p0!=p1)prepare(false);
     Lists child;
     close<2>(f2,g3,g2,ids[2],split?&child[2]:nullptr);
     if(g2.used.empty())return;
     close<1>(f1,g2,f3,ids[1],split?&child[1]:nullptr);
     // Reuse f3 storage for the five-edge suffix.
     if(f3.used.empty())return;
     for(int index:ids[0]){
       auto [i,j,charge,on,c,id]=a[index];
       int d=charge;
       if(d<f3.L[j]||d>f3.R[j])continue;
       int b=f3[j][d+(on?0:f3.w)];
       if(b>-c)continue;
       if(split)child[0].push_back(index);
       else best[id][0]=min(best[id][0],b);
     }
     if(split&&!child[0].empty())partition(lo,hi,levels-1,child);
   }
   void partition(int lo,int hi,int levels,Lists& ids){
     // Sort the first arcs separately from the common later arcs.
     int x1=INT_MAX,x2=0,z1=INT_MAX,z2=0;
     for(int r=lo;r<hi;r++){
       Node s=v[order[r]];
       x1=min(x1,s.w);x2=max(x2,s.w);z1=min(z1,s.z);z2=max(z2,s.z);
     }
     int mid=(lo+hi)/2;
     bool vertical=6*(z2-z1)>x2-x1;
     nth_element(order.begin()+lo,order.begin()+mid,order.begin()+hi,[&](int i,int j){
       if(vertical)return tie(v[i].z,v[i].w)<tie(v[j].z,v[j].w);
       return tie(v[i].w,v[i].z)<tie(v[j].w,v[j].z);
     });
     vector<char> side(v.size(),0);
     for(int r=mid;r<hi;r++)side[order[r]]=1;
     auto front=move(ids[0]);
     for(int j:{0,1}){
        ids[0].clear();
        for(int index:front)if(side[a[index].i]==j)ids[0].push_back(index);
        visit(j?mid:lo,j?hi:mid,levels,ids);
     }
   }
   void run(int levels){
     Lists ids;
     for(int j:{1,2}){
       ids[j].resize(a.size());
       iota(ids[j].begin(),ids[j].end(),0);
     }
     for(int l=0,r;l<(int)order.size();l=r){
        r=l+1;
        int m=v[order[l]].m;
        while(r<(int)order.size()&&v[order[r]].m==m)r++;
        ids[0].clear();
        for(int i=0;i<(int)a.size();i++){
          Node s=v[a[i].i];if(s.m==m&&s.z>=0)ids[0].push_back(i);
        }
        visit(l,r,levels,ids);
     }
   }
 };
 void six(){
    int steps=divi>=5?0:divi>=3?2:divi>1?3:5;
    if(n<=N0)steps=1;
    if(n==2*N0)steps=min(4,steps);
    int leaf=divi>=5?50:divi>=3?33:divi>1?22:11;
    Legs solve(*this,high-low,leaf);
    solve.run(steps);
    for(size_t i=0;i<E.size();i++){
       auto x=solve.best[2*i],y=solve.best[2*i+1];
       Edge& e=E[i];
       e.rest=max({x[0],x[1],x[2]});
       if(e.a!=e.b && e.a!=V[e.b].r)e.rest=max({e.rest,y[0],y[1],y[2]});
    }
 }
 void filter(const vector<Region>& rows,Options& opts,const vector<Corners>& lut){
   scan<true>(rows,opts,lut);
   if(E.empty())return;
   vector<int>().swap(tab);
   link();
   six();
   vector<Arc>().swap(directed);
   size_t lim=65536;while(lim<=E.size()*2)lim*=2;
   tab.assign(lim,-1);
   for(int i=0;i<(int)E.size();i++){
      auto e=E[i];findslot(e.a,e.b,e.g,e.on)=i;
   }
   scan<false>(rows,opts,lut);
 }
};
U flags[17];
using BoxList=vector<Region>;
Z heightBound;
// Write only. Fresh runs always enumerate from the root. Each file
// contains exactly the frontier from one completed node of the DFS.
void save_node(I axis,int depth,int n,int h,int angle,int height,size_t left,
               const BoxList& rows){
  const char *path=getenv("FAN_SAVE");
  if(!path||!*path)return;
  static int num=0;
  string name=string(path)+"/"+to_string(num++)+".bin";
  string temp=name+".tmp";
  ofstream f(temp,ios::binary|ios::trunc);
  f.exceptions(ios::failbit|ios::badbit);
  f<<axis.l<<" "<<axis.h<<" "<<depth<<" "<<n<<" "<<h<<" "<<angle<<" "<<height
   <<" "<<heightBound<<" "<<scores<<" "<<trans<<" "<<left<<" "<<rows.size()<<"\n";
  static_assert(sizeof(Region)==24);
  f.write(reinterpret_cast<const char*>(rows.data()),rows.size()*sizeof(Region));
  f.close();
  if(rename(temp.c_str(),name.c_str()))abort();
}
bool search(I axis,int n,int h,int depth,const BoxList* prev,int angle,int height){
 assert(depth<28&&n<=8192&&h<=2048);
 Mesh mesh(n,h,axis);
 if(!prev)heightBound=mesh.zlim;
 assert(mesh.zlim<=heightBound);
 mesh.zlim=heightBound;
 int Q=Q0*(n/N0);
 vector<Corners> lut;
 for(int e=0;e<=n+Q+2;e++)lut.emplace_back(e-1);
 Options opts;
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
#ifdef SCREEN
    if(!w.flat&&(allow>>1))allow&=w.allowed();
#endif
    if(!allow)return;
    Matrix costs;
    w.lower(allow,costs);
#ifdef IMPROVE
    U mask=0;
    for(int k=0;k<=16;k++)if(allow&flags[k])mask|=1u<<k;
    w.improve(costs,mask,e);
#endif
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
       if((i==j&&x>y)||(i<j&&x<0&&x+y==-1)||x+y+1<0||!mesh.possible({i,x})||!mesh.possible({j,y}))continue;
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
 printf("interval %ld %ld ",axis.l,axis.h);printf("depth %d n %d h %d wedges %zu opts %zu",depth,n,h,rows.size(),opts.size());fflush(stdout);
 vector<int> passes=n==N0?vector<int>{6}:vector<int>{7,3,1};
 if(n==N0&&h==H0)passes={8};
 if(n>2*N0 && opts.size()<380000)passes={4,1};
 if(n==4*N0 && h>=4*H0)passes.push_back(1);
 int last=0;
 for(int d:passes){
    if(opts.empty()||(last==1&&opts.size()<1300000))break;
    last=d;
    for(int e=0;e<2;e++)Walks(n,h,d,e,Q).filter(rows,opts,lut);
    opts.thin();
    printf(" -> %d:%zu",d,opts.size());fflush(stdout);
 }
 printf(" CPU %.3f\n",elapsed());fflush(stdout);
 if(opts.empty()){save_node(axis,depth,n,h,angle,height,0,{});return true;}
 if(attack){puts("unresolved at root (penalty control)");return false;}
 for(size_t ix=0;ix<opts.size();ix++){auto& o=opts[ix];rows[o.row].labels|=1u<<o.label;}
 size_t left=opts.size();
 opts=Options{};
 erase_if(rows,[](auto &r){return !r.labels;}); rows.shrink_to_fit();
 save_node(axis,depth,n,h,angle,height,left,rows);
 int f=2,g=2;
 if(n==N0&&h==H0)f=1;
 else if(n==N0)g=1;
 else if(left>100000||rows.size()>90000){
    if(7*h<n || (left>2130000 && 4*h<n)) f=1;
    else g=1;
 }
 if(n>=4*N0&&axis.h-axis.l>(n>=16*N0?rat(9,10000):n>=8*N0?rat(20,10000):rat(51,10000))){
   Z mid=(axis.l+axis.h)/2;
   return search({axis.l,mid},n,h,depth+1,&rows,1,1)&&search({mid,axis.h},n,h,depth+1,&rows,1,1);
 }
 return search(axis,n*f,h*g,depth+1,&rows,f,g);
}
int main(int argc,char** argv){
 assert(argc==7);
 setvbuf(stdout,nullptr,_IOLBF,0);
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
