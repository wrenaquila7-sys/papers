I64 rings[8];
struct Ring{
  using Node=pair<int,int>;
  Fill &p;int mask;
  Ring(Fill&g,int m):p(g),mask(m){}
  vector<Node> vert;
  vector<vector<int>> at;
  int path[16],e;
  bool place(int i,int j,int old[6][6]){
     auto [a,u]=vert[i];auto [b,v]=vert[j];if(a==b)return false;
     Simplex t{};t.add(0,0);t.add(e,X);t.add(a,u);t.add(b,v);
     if(!p.can(t,-1))return false;
     for(int k:{0,e,a,b})for(int h:{0,e,a,b})if(h>k){
        if(!p.valid_edge(k,h,t.x[h]-t.x[k]))return false;
        old[k][h]=p.H[k][h].n;
     }
     p.add_tet(t);
     return true;
  }
  void search(int L,uint64_t bits,int start){
     assert(L<=12);int i=path[L-1];
     for(int j:at[i]){
        if(j==start){
           if(L<3||i<path[1])continue;
        }else if(j<start||(bits>>j&1))continue;
        int old[6][6],before=p.nf;
        if(!place(i,j,old))continue;
        if(!p.length(50)){
           if(j==start){
              rings[e]++;
              if(e==1)Ring(p,mask).list(2);
              else{
                 rings[3]++;
                 p.level=mask|(p.incident[5]?0:8);p.run();p.level=-1;
                 cout<<"ring "<<rings[3]<<" "<<fillcnt[0]<<endl;
              }
           }else{
              path[L]=j;search(L+1,bits|(1ULL<<j),start);
           }
        }
        p.pop(before,old);
     }
  }
  void list(int which){
     e=which;
     bool spare=!p.incident[5];
     if(spare)mask|=4;
     for(int k=3;k<6;k++)for(int u:D){
        if(x(u)+(mask>>(k-3)&1)!=1)continue;
        if(!p.valid_edge(0,k,u)||!p.valid_edge(e,k,u-X))continue;
        vert.emplace_back(k,u);
     }
     int n=vert.size();if(n<3)return;
     assert(n<64);
     at.resize(n);
     for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        int old[6][6],before=p.nf;
        if(!place(i,j,old))continue;
        if(!p.length(60)){at[i].push_back(j);at[j].push_back(i);}
        p.pop(before,old);
     }
     for(int i=0;i<n;i++)if(at[i].size()>=2){
        path[0]=i;search(1,1ULL<<i,i);
     }
  }
};
