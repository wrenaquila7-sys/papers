using I64=long long;
I64 stats1[20];
#define STRONG
#include "../lone/fill.h"
#include "rings.h"
void process(){
 assert(V0.n==4&&V0[2]==Y-X);
 for(auto [i,j,k]:faces){assert(i!=3&&j!=2);}
 for(auto q:surv){
    stats1[6]++;
    bool bad=false;
    Fill p{};p.H[0][1]=U;p.H[0][2]=V0;p.H[1][2]=W0;p.sum=4+V0.n+W0.n;
    p.incident[0]=4+V0.n;p.incident[1]=4+W0.n;p.incident[2]=V0.n+W0.n;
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
    if(stats1[9]%100==0)cout<<"count "<<stats1[6]<<" "<<stats1[9]<<" "<<fillcnt[0]<<" "<<(double)clock()/CLOCKS_PER_SEC<<endl;
    if(p.length(25))continue;
    stats1[10]++;Ring(p).list(1);
 }
 cout<<"links "<<rings[1]<<" "<<rings[2]<<" "<<rings[4]<<endl;cout<<"done "<<stats1[6]<<" "<<stats1[9]<<" "<<stats1[10]<<" ";
 for(int i=0;i<=6;i++)cout<<fillcnt[i]<<" ";
 cout<<double(clock())/CLOCKS_PER_SEC<<endl;
}
