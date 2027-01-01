struct Local:Test{
   M opt[24][4]={},starMask[6]={};int apex[24][4]={};
   void init(string s){
      Model::init(s);
      for(int i=0;i<24;i++){
         int a=i/4,b=(a+1)%6,c=(a+2)%6,d=(a+3)%6;
         auto e=[&](int a,int b){return pairEdge[min(a,b)][max(a,b)]&Q[i];};
         opt[i][0]=e(a,d)|e(b,c);opt[i][1]=e(a,c)|e(b,d);
         opt[i][2]=inc[b]&Q[i];opt[i][3]=inc[c]&Q[i];
         apex[i][2]=1<<b;apex[i][3]=1<<c;
      }
   }
   M forbidden=0;
   M support,avail;
   U used;
   map<int,int> validAt;
   M inactive[64]={};
   int len;
   int seq[24];M left[25]={},unique[24]={};
   long long examined=0,combs=0,good=0,tries=0;
   map<tuple<M,M,int>,int> sols;
   bool consistent(M w){
      int parent[6]={0,1,2,3,4,5},off[6]={};
      for(M t=w;t;t&=t-1){
         int i=low(t),a=A[i],b=B[i];
         int v=dx[i]+128*dy[i]+off[a]-off[b];
         int ca=parent[a],cb=parent[b];
         if(ca==cb){if(v)return false;continue;}
         for(int j=0;j<6;j++)if(parent[j]==cb)parent[j]=ca,off[j]+=v;
      }
      return true;
   }
   bool final(M walls,M twice,int star){
      if(!consistent(walls))return false;
      combs++;sols[{walls,twice,star}]++;
      return false;
   }
   bool dfs(int k,M once,M twice,int star){
      M w=support&~(once|left[k]);
      if(w&(forbidden|inactive[star]))return false;
      if(k==len)return final(w,twice,star);
      int i=seq[k];
      for(int j=0;j<4;j++){
         M z=opt[i][j];int r=apex[i][j];
         if((twice&z)||(r&star))continue;
         if(dfs(k+1,once|z,twice|(z&once),star|r))return true;
      }
      return false;
   }
   void run(U s,M e){
      used=s;support=e;len=0;forbidden=0;
      for(int i=0;i<3;i++){
         auto q=pairEdge[i][i+3]&e;
         if(popcount(q)==3)forbidden|=q;
      }
      for(int i=1;i<64;i++)inactive[i]=inactive[i&(i-1)]|inc[low(unsigned(i))];
      for(U z=s;z;z&=z-1){
          int i=low(z);seq[len++]=i;
          unique[i]=0;
          for(M t=Q[i];t;t&=t-1)if(popcount(byedge[low(t)]&s)==1)unique[i]|=t&-t;
      }
      sort(seq,seq+len,[&](int a,int b){return popcount(unique[a]&forbidden)>popcount(unique[b]&forbidden);});
      left[len]=0;
      for(int k=len-1;k>=0;k--)left[k]=left[k+1]|Q[seq[k]];
      combs=0;sols.clear();
      dfs(0,0,0,0);
   }
};
