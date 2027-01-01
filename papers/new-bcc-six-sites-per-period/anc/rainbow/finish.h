   // Use group totals as constraints, then enumerate any unresolved choices.
   bool test_graph(const vector<int>& state){
      Graph H;
      for(int i=0;i<10;i++)H.add(pairs[i][0],pairs[i][1],G[i]);
      int chosen[5]={};
      auto addtet=[&](const Tet&t){
         int x[6],i=0;FOREACH(e,t.edges)x[i++]=ind(e);
         assert(i==6);H.tet(x[0],x[1],x[2],x[3],x[4],x[5]);
      };
      for(int i=0;i<int(tet.size());i++)if(state[i]==1){
         chosen[tet[i].miss]++;addtet(tet[i]);
      }
      for(int k=0;k<5;k++){
         int u=H.test.size();
         for(int i=0;i<int(tet.size());i++)if(tet[i].miss==k&&!state[i])addtet(tet[i]);
         H.pack(u,p.r(k)-chosen[k],16);
      }
      return H.bad();
   }
   void uniform(const vector<int>&state){
      int w[60]={},t=0;
      for(int i=0;i<int(tet.size());i++)if(state[i]==1){
         t++; FOREACH(e,tet[i].edges)w[ind(e)]++;
      }
      assert(t==p.T());
      Matrix H{4};
      for(int i=0;i<10;i++)for(int j=0;j<G[i].n;j++)H.put(pairs[i][0],pairs[i][1],G[i][j],w[offset[i]+j]);
      H.cost=16*t;
      bool eq=false;
      stats[20]++;
      if(H.check(&eq)){
         if(eq){
            assert(t==30);stats[21]++;
            cout<<"TIGHT "<<p<<" t="<<t<<endl;
            for(int i=0;i<10;i++){cout<<G[i];for(int j=0;j<G[i].n;j++)cout<<" "<<w[offset[i]+j];cout<<endl;}
            for(int j=0;j<7;j++){for(int k=0;k<7;k++)cout<<H.g[j][k]<<" ";cout<<endl;}
         }
         return;
      }
      if(test_graph(state)){stats[22]++;return;}
      cout<<"FAIL "<<p<<" t="<<t<<endl;
      for(auto u:G)cout<<u<<endl;
      exit(3);
   }
   void solve(vector<int> state,bool root=false){
      stats[17]++;
      int m=tet.size();
      for(;;){
         int pf[512]={},sf[512]={},pe[60]={},se[60]={},pc[5]={},sc[5]={};
         int used=0;
         for(int i=0;i<m;i++)if(state[i]>=0){
            auto &t=tet[i];
            int s=state[i];used+=s;pc[t.miss]++;sc[t.miss]+=s;
            for(int u:t.faces)pf[u]++,sf[u]+=s;
            FOREACH(e,t.edges)pe[ind(e)]++,se[ind(e)]+=s;
         }
         for(int j=0;j<ntri;j++)if(sf[j]>2||(sf[j]&&pf[j]<2))return;
         for(int j=0;j<n;j++)if(pe[j]<3)return;
         for(int j=0;j<5;j++)if(pc[j]<p.r(j)||sc[j]>p.r(j))return;
         bool change=false;int next=-1,best=-1;
         for(int i=0;i<m;i++)if(!state[i]){
            auto &t=tet[i];
            int c=t.miss;
            bool req=pc[c]==p.r(c),ex=sc[c]==p.r(c);
            int score=0;
            for(int j:t.faces){
               req|=sf[j]&&pf[j]==2;ex|=pf[j]<2||sf[j]==2;
               score+=sf[j]*1000+100/pf[j];
            }
            FOREACH(e,t.edges)req|=pe[ind(e)]==3;
            if(req&&ex)return;
            if(req||ex){change=true;state[i]=req?1:-1;}
            if(score>best)next=i,best=score;
         }
         if(change)continue;
         if(next<0){uniform(state);return;}
         if(root&&test_graph(state)){stats[18]++;return;}
         state[next]=1;solve(state);state[next]=-1;solve(move(state));
         return;
      }
   }
