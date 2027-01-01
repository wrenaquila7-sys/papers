I64 rings[8];
struct Ring{
  using Node=pair<int,int>;
  Fill &p;
  Ring(Fill&g):p(g){}
  vector<Node> vert;
  vector<vector<int>> at;
  int path[16],e,offset;
  bool place(int i,int j,int old[6][6]){
     auto [a,u]=vert[i];auto [b,v]=vert[j];if(a==b)return false;
     Simplex t{};t.add(0,0);t.add(e,offset);t.add(a,u);t.add(b,v);
     if(!p.can(t,-1))return false;
     for(int k:{0,e,a,b})for(int h:{0,e,a,b})if(h>k){
        if(!p.valid_edge(k,h,t.x[h]-t.x[k]))return false;
        old[k][h]=p.H[k][h].n;
     }
     p.add_tet(t);
     return true;
  }
  void search(int L,bitset<256> bits,int start){
     assert(L<=12);int i=path[L-1];
     for(int j:at[i]){
        if(j==start){
           if(L<3||i<path[1])continue;
        }else if(j<start||bits[j])continue;
        int old[6][6],before=p.nf;
        if(!place(i,j,old))continue;
        if(!p.length(50)){
           if(j==start){
              rings[e]++;
              {
                 rings[3]++;
                 if(e==1)Ring(p).list(2);
                 else{
                     rings[4]++;
                     if(rings[4]<=10||!(rings[4]%100))cout<<"pair "<<stats1[9]<<" "<<rings[4]<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
                     p.run();
                 }
                 if(!(rings[3]%1000))cout<<"ring "<<rings[3]<<" "<<fillcnt[0]<<endl;
              }
           }else{
              path[L]=j;search(L+1,bits|(bitset<256>(1)<<j),start);
           }
        }
        p.pop(before,old);
     }
  }
  void list(int which){
     e=which;offset=e==1?Z:Y-X;
     bool spare=!p.incident[5];
     for(int k=3;k<6;k++)for(int u:D){
        if(spare&&k==5&&u<0)continue;

        if(!p.valid_edge(0,k,u)||!p.valid_edge(e,k,u-offset))continue;
        vert.emplace_back(k,u);
     }
     int n=vert.size();if(n<3)return;
     assert(n<=256);
     at.resize(n);
     for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        int old[6][6],before=p.nf;
        if(!place(i,j,old))continue;
        if(!p.length(60)){at[i].push_back(j);at[j].push_back(i);}
        p.pop(before,old);
     }
     for(int i=0;i<n;i++)if(at[i].size()>=2){
        path[0]=i;search(1,bitset<256>(1)<<i,i);
     }
  }
};
