using I64=long long;
I64 stats1[20];
#define STRONG
#include "fill.h"
#include "bridge.h"
#include "rings.h"
void process(){
 for(auto q:surv){
    vector<int> masks;
    stats1[6]++;
    bool bad=false;
    {
       bool ok=false;
       for(int m=0;m<8;m++){
          int side[6]={};bool fail=false;
          for(int i=0;i<3;i++){
             int z=m>>i&1;
             auto &s=sets1[q[i]];
             for(auto [f,r]:s.w){
                int y=z+x(r);
                if(y<0||y>1||(side[f]>>y&1)){fail=true;break;}
                side[f]|=1<<y;
             }
          }
          if(!fail){ok=true;masks.push_back(m);}
       }
       if(!ok)continue;
    }
    stats1[8]++;
    Fill p{}; p.H[0][1]=U;p.H[0][2]=V0;p.H[1][2]=W0;p.sum=10;
    p.incident[0]=7;p.incident[1]=7;p.incident[2]=6;
    for(int l=0;l<3;l++){
       for(auto [f,x]:sets1[q[l]].w){
          auto [i,j,k]=faces[f];
          Simplex t{};t.add(0,0);t.add(1,U[i]);t.add(2,V0[j]);t.add(l+3,x);
          for(int g:{0,1,2,3+l})if(p.fi.count(t.face(g))&&p.f[p.fi[t.face(g)]].n>=2)bad=true;
          if(!bad)p.add_tet(t);
       }
    }
    if(bad)continue;
    stats1[9]++;
    if(stats1[9]%200==0)cout<<"count "<<stats1[6]<<" "<<stats1[8]<<" "<<stats1[9]<<" "<<rings[3]<<" "<<(double)clock()/CLOCKS_PER_SEC<<endl;
    if(p.length(50))continue;
    {bool ok=false;for(int m:masks)if(bridge(p,m)){ok=true;Ring(p,m).list(1);}if(ok)links[2]++;}
 }
 cout<<"rings "<<rings[1]<<" "<<rings[2]<<" "<<rings[3]<<endl;cout<<"links "<<links[0]<<" "<<links[1]<<" "<<links[2]<<endl;cout<<"done "<<stats1[6]<<" "<<stats1[8]<<" "<<stats1[9]<<" ";
 for(int i=0;i<=6;i++)cout<<fillcnt[i]<<" ";
 cout<<double(clock())/CLOCKS_PER_SEC<<endl;
}
