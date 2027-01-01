#include "order.h"
#include "dual.h"
#include "loc.h"
#include "eligible.h"
#include "chains.h"
struct Main:ChainTest{
 long long config=0,classes=0;
 bool winding(U s,M e){
    Local::run(s,e);setup();
    config+=combs;classes+=sols.size();
    for(auto [k,m]:sols){
        auto [w,t,r]=k;
        if(eligible(w,t,r)&&!dual(s,e,w,t,13)&&!finish(w,t,r)){
           cerr<<"left "<<s<<" "<<e<<" "<<w<<" "<<t<<" "<<r<<endl;
           return false;
        }
    }
    return true;
 }

 vector<bool> passed;
 long long count[25][6]={};
 int examples=0;
 void process(U S,M E){
      auto &a=count[popcount(S)];
      a[0]++;
      for(U z=S;z;z&=z-1)if(passed[S^(z&-z)]){passed[S]=true;return;}
      a[1]++;
      if(!rank2(S))return;
      a[2]++;
      if(flat(S)){passed[S]=true;return;}
      a[3]++;
      if(dual(S,E)){passed[S]=true;return;}
      a[4]++;
      assert(winding(S,E));
 }
 void recurse(int i,U S,M E){
      if(i==6){process(S,E);return;}
      for(int m=1;m<16;m++){
         M F=E|bits[i][m];
         if(i>=3){
            auto y=F>>(6*(i-3)+4);
            if((y&(y>>18)&3)==3)continue;
         }
         recurse(i+1,S|(m<<(4*i)),F);
      }
 }
 void run(){
     passed.resize(1<<24);recurse(0,0,0);long long sum[6]={};
     for(int i=6;i<25;i++)if(count[i][2]){
        cout<<i;for(int j=0;j<5;j++)cout<<" "<<count[i][j],sum[j]+=count[i][j];cout<<endl;
     }
     cout<<"combs "<<config<<" "<<classes;
     for(int i=0;i<3;i++)cout<<" "<<counts[i];
     for(int i=0;i<6;i++)cout<<" "<<tally[i];
     cout<<endl;
     cout<<"total";for(int j=0;j<5;j++)cout<<" "<<sum[j];cout<<" probes "<<probes<<" exact "<<attempts<<" time "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
};
int main(){string s;while(cin>>s){cout<<s<<endl;Main p;p.init(s);p.run();}}
