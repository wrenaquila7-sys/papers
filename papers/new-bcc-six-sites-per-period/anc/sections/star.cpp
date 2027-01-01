#include "../six/match.cpp"
#include "../independent/enhanced.h"
using Mask=unsigned long long;
set<tuple<int,int,int,Mask>> result;
int tab[256][256];int cls[20]={};
int num[9][9][10],configs[9][9][10];
struct Sym{
 V o,x0,y0,z0;
 V app(V v)const{return x(v)*x0+y(v)*y0+z(v)*z0;}
 Shape apply(Shape t)const{for(int&v:t)v=app(v);sort(t.begin(),t.end());return t;}
};
vector<Sym> syms;
int main(){
 ofstream tfile("shapes");
 anchor=big=4;
 gen();
 for(int o:U)for(int a:U)for(int b:U)for(int c:U){
    Sym s{o,a-o,b-o,c-o};
    if(abs(det(s.x0,s.y0,s.z0))==1&&s.apply(U)+o==U)syms.push_back(s);
 }
 assert(syms.size()==24);
 for(int i=1;i<8;i++)for(int j=1;j<=i;j++){
    if(shapes[i].empty()||shapes[j].empty())continue;
    for(auto v:shapes[i])for(auto w:shapes[j]){
       int l[100],n=0;
       for(int y:v)for(int x:w)for(int u:U)l[n++]=y-u-x;
       sort(l,l+n);
       for(int k=0;k<n;){int zz=k+1;while(zz<n&&l[zz]==l[k])zz++;
         int h=zz-k;
         assert(h<=16);
         auto r=Match(v,w+l[k]);k=zz;
         if(h<2)continue;
         bool keep=true;
         for(auto &s:syms)for(int inv=0;inv<=(i==j);inv++){
            Shape a=s.apply(inv?r.w.neg():r.v),b=s.apply(inv?r.v.neg():r.w);
            b=b-s.o-a[0];a=a.norm();
            if(tie(a,b)<tie(r.v,r.w)){keep=false;break;}
         }
         if(!keep)continue;
         assert(h==r.q&&h<=16);
         auto g=r.graph();
         cls[0]++;if(g.bad())continue;cls[1]++;
         for(int need=min(h,5);need>=2;need--){
           bool found=false;
           for(int mask=0;mask<1<<h;mask++)if(popcount(unsigned(mask))==need){
              Graph p=g;
              for(int z=0;z<h;z++)if(mask>>z&1)
                 p.face(r.a[z],4+r.b[z],4+r.v.n+r.c[z]);
              cls[2]++;if(p.bad(60))continue;cls[3]++;
              if(need>=3&&Extended(p).extra(240))continue;cls[4]++;
              if(need>=3)for(auto &s:syms)for(int inv=0;inv<=1;inv++){
                 Shape V=s.apply(inv?r.w.neg():r.v);
                 Shape W=s.apply(inv?r.v.neg():r.w)-s.o;
                 int a=0,b=0;
                 for(int u:V)a|=1<<par(u);
                 for(int u:W)b|=1<<par(u);
                 Mask ff=0;
                 for(int z=0;z<h;z++)if(mask>>z&1){
                    int u=par(s.app(U[r.a[z]])+s.o);
                    int l=par(s.app(inv?-r.w[r.c[z]]:r.v[r.b[z]]));
                    ff|=1ULL<<(8*u+l);
                 }
                 assert(popcount(ff)==need);
                 tfile<<a<<" "<<b<<" "<<need<<" "<<ff;
                 for(int u:V)tfile<<" "<<u;
                 for(int u:W)tfile<<" "<<u;
                 tfile<<"\n";
              }
              for(const auto &s:syms)for(int v=0;v<8;v++){
                int a=0,b=0;
                for(int u:r.v)a|=1<<(par(s.app(u))^v);
                for(int u:r.w)b|=1<<(par(s.app(u)-s.o)^v);
                Mask x=0,y=0;
                for(int z=0;z<h;z++)if(mask>>z&1){
                   int t=par(s.app(U[r.a[z]])+s.o);
                   int l=par(s.app(r.v[r.b[z]]))^v;
                   x|=1ULL<<(8*t+l);y|=1ULL<<(8*t+(l^t));
                }
                assert(popcount(x)==need&&popcount(y)==need);
                result.emplace(a,b,need,x);
                result.emplace(b,a,need,y);
                tab[a][b]=tab[b][a]=max(tab[a][b],need);
              }
           }
         }
       }
    }
 }
 ofstream z("sfaces");
 for(auto [a,b,q,t]:result)z<<a<<" "<<b<<" "<<q<<" "<<t<<"\n";
 cout<<result.size()<<endl;
 ofstream o("scap");
 for(int a=0;a<256;a++)for(int b=0;b<256;b++)if(tab[a][b])o<<a<<" "<<b<<" "<<tab[a][b]<<"\n";
 cout<<"counts ";for(int i=0;i<=4;i++)cout<<cls[i]<<" ";cout<<double(clock())/CLOCKS_PER_SEC<<endl;
}
