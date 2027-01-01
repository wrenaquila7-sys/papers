#include "order.h"
#include "dual.h"
#include "loc.h"
#include "eligible.h"
#include "chains.h"
#include "top.h"
#include "search.h"
struct Main:Sectors{
 vector<bool> passed;
 long long count[25][6]={};
 int examples=0;
 void process(U S,M E){
      auto &a=count[popcount(S)];
      a[0]++;
      for(U z=S;z;z&=z-1)if(passed[S^(z&-z)]){passed[S]=true;return;}
      a[1]++;
      if(popcount(S)<5)return;
      a[2]++;
      
      a[3]++;
      
      a[4]++;
      int u=0;for(int i=0;i<6;i++)if((S>>(4*i)&15)==0)u++;counts[u]++;zero=u;
      auto &rec=record[u];rec[0]++;
      if(!prepare(S,E))return;
      rec[1]++;
      int k=kind(S);
      if(k==0||k==4)return;
      rec[2]++;
      if(flat(S)){passed[S]=true;return;}
      if(dual(S,E,0,0,7)){passed[S]=true;return;}
      rec[3]++;
      if(forced&&dual(S,E,forced,0,9))return;
      rec[4]++;
      configs(S,E);if(!sols.empty()){rec[5]++;if(search())rec[11]++;}
 }
 void recurse(int i,U S,M E){
      if(i==6){process(S,E);return;}
      for(int m=0;m<16;m++){
         M F=E|bits[i][m];
         if(i>=3){
            auto y=F>>(6*(i-3)+4);
            if((y&(y>>18)&3)==3)continue;
         }
         recurse(i+1,S|(m<<(4*i)),F);
      }
 }
 long long counts[7]={};void run(){
     passed.resize(1<<24);recurse(0,0,0);long long tot[12]={};
     for(int i=0;i<7;i++){cout<<"z "<<i;for(int j=0;j<12;j++){cout<<" "<<record[i][j];tot[j]+=record[i][j];}cout<<endl;}
     cout<<"total";for(auto v:tot)cout<<" "<<v;cout<<" probes "<<probes<<" exact "<<attempts<<" time "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
};
int main(){string s;while(cin>>s){cout<<s<<endl;Main p;p.code=s;p.init(s);p.run();}}
