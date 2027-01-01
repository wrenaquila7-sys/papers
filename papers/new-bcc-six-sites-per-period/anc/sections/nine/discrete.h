long long walks,steps,solutions;int counts[2];
using Step=pair<int,int>;
struct Route{
   set<vector<int>> done;
   U initial;
   int avail[Q]={};
   int ok[N]={};
   vector<int> F[N];
   vector<Step> past;
   struct State{
       int bits;
       vector<pair<int,U>> flips;
   };
   map<U,State> states;
   void dfs(U state,int used,int tot){
       steps++;
       if(used==Q-1&&!tot){
           if(state!=initial)return;
           walks++;
           Timed fit;int sw=0;
           for(auto [t,m]:past){
              if(t<N){for(int f:F[t])fit.record(f,sw,t);sw|=1<<t;}
              else fit.record(m,sw,-1);
           }
           assert(sw==Q-1);
           vector<int> key;
           for(auto x:fit.L){
             int k=0;for(int i=0;i<4;i++)k|=1<<(x.v[i]+N*x.b[i]);
             key.push_back((k&(Q-1))?k:k>>N);
           }
           sort(key.begin(),key.end());
           if(!done.insert(key).second)return;
           solutions++;
           if(!fit.balance()&&!fit.rich()){
              denied++;cerr<<"miss "<<solutions<<endl;
              for(auto x:fit.L){for(int i=0;i<4;i++)cerr<<x.v[i]+10*x.b[i]<<" ";cerr<<endl;}
              exit(1);
           }
           return;
       }
       auto &a=states.at(state);
       for(int y=a.bits&~used;y;y&=y-1){
          int i=low(y);if(!used&&i)break;


          past.emplace_back(i,ok[i]);dfs(state,used|(1<<i),tot);past.pop_back();
       }
       if(!used||!tot)return;
       for(auto [m,n]:a.flips)if(avail[m]){

          avail[m]--;past.emplace_back(N+m,m);dfs(n,used,tot-1);past.pop_back();avail[m]++;
       }
   }
   bool run(){
       counts[0]++;
       U e=0;for(int m:chosen)e|=diags[m],avail[m]++;
       for(int i=0;i<N;i++)for(int f=0;f<Q;f++)if(opp[i][f])ok[i]|=f,F[i].push_back(f);
       vector<U> X;
       for(U x=e;x;x=(x-1)&e)if(popcount(x)==N-3){
          bool yes=true;
          for(int q:quads)if((x&diags[q])==diags[q]){yes=false;break;}
          if(!yes)continue;
          int bits=0;
          for(int i=0;i<N;i++){
             U y=0;for(int f:F[i])y|=allpairs[f];
             if(!(y&~(x|rim)))bits|=1<<i;
          }
          states[x|rim].bits=bits;
       }
       for(auto &[x,u]:states)for(int m:quads)if(avail[m]){
           U z=x^diags[m];
           if(states.count(z)&&!(allpairs[m]&~(x|z)))u.flips.emplace_back(m,z);
       }
       for(auto &[x,u]:states)if(u.bits&1){
           initial=x;dfs(x,0,R);
       }
       if(counts[0]%10==1)cerr<<"progress "<<counts[0]<<" "<<steps<<" "<<walks<<" "<<solutions<<" "<<imax<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
       return !denied;
   }
};
