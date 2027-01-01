long long walks,steps,solutions;int counts[2];
using Step=pair<int,int>;
struct Hist{
  int v[7]={},u=0;
  void tet(int t,int used,int i){
     int a[4],b[4],n=0;
     for(int h=t;h;h&=h-1){
        int j=low(h);a[n]=j;b[n++]=used>>j&1;
        if(j==i){a[n]=j;b[n++]=1;}
     }
     assert(n==4);
     for(int j=0;j<4;j++)for(int k=0;k<j;k++){
        int t=b[j]-b[k];
        v[a[j]]+=t;v[a[k]]-=t;u+=t*t;
     }
  }
};
struct Route{
   U initial;
   int avail[128]={};
   int ok[7]={};
   vector<int> F[7];
   vector<Step> past;
   struct State{
       int bits;
       vector<pair<int,U>> flips;
   };
   map<U,State> states;
   Entry l[7][7];V d0=0,minimum=LLONG_MAX;
   bool allowed(int a,int m){
      for(int j=int(past.size())-1;j>=1;j--){
         auto [b,p]=past[j];if(m&p)break;
         if(a<b)return false;
      }
      return true;
   }
   void dfs(U state,int used,int tot,const Hist&h){
       steps++;
       if(used==127&&!tot){
           if(state!=initial)return;
           walks++;
           Entry b[7][7];memcpy(b,l,sizeof b);
           for(int i=0;i<6;i++)b[i][6]={h.v[i+1],0};
           b[6][6]={h.u,0};
           V d;V s=minors(b,7,0,d);
           assert(s>0&&d>0&&(!d0||d==d0));d0=d;minimum=min(minimum,s);
           return;
       }
       auto &a=states.at(state);
       for(int y=a.bits&~used;y;y&=y-1){
          int i=low(y);if(!used&&i)break;
          if(!allowed(i,ok[i]))continue;
          Hist r=h;for(int t:F[i])r.tet(t,used,i);
          past.emplace_back(i,ok[i]);dfs(state,used|(1<<i),tot,r);past.pop_back();
       }
       if(!used||!tot)return;
       for(auto [m,n]:a.flips)if(avail[m]&&allowed(7+m,m)){
          Hist r=h;r.tet(m,used,-1);
          avail[m]--;past.emplace_back(7+m,m);dfs(n,used,tot-1,r);past.pop_back();avail[m]++;
       }
   }
   bool run(Entry (&a)[7][7],int T,U D){
       counts[0]++;
       memcpy(l,a,sizeof l);
       for(int i=0;i<6;i++)for(int j=i;j<6;j++)l[i][j].b=0;
       U e=0;for(int m:chosen)e|=diags[m],avail[m]++;
       for(int i=0;i<7;i++)for(int f=0;f<128;f++)if(opp[i][f])ok[i]|=f,F[i].push_back(f);
       vector<U> X;
       for(U x=e;x;x=(x-1)&e)if(popcount(x)==4){
          bool yes=true;
          for(int q:quads)if((x&diags[q])==diags[q]){yes=false;break;}
          if(!yes)continue;
          int bits=0;
          for(int i=0;i<7;i++){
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
           initial=x;dfs(x,0,R,Hist{});
       }
       if(!d0)return true;
       counts[1]++;
       I p=I(500)*T*T*T*d0,q=I(27)*25*minimum;
       I t=(p+q-1)/q;assert(t>0&&t<=4096);V u;
       Entry z[7][7];memcpy(z,a,sizeof z);
       if(minors(z,6,t,u)>0)return true;
       return extra(a,D,16*T,int(I(1024)*minimum/d0),true);
   }
};
