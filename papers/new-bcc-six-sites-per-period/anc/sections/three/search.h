struct Sectors:Top {
   M group2,forced,notw,need;
   M sector[6][16],dbl[6][16];
   U vq[6]={},ng[6][24]={},ne[36][24]={};
   int sizev[6];M rims=0;
   U grow(U s,U *around){
      U a=s&-s,b=a;
      while(b){
          U c=around[low(b)]&s&~a;
          b=(b&(b-1))|c;a|=c;
      }
      return a;
   }
   void init(string s){
     Eligible::init(s);
     for(int i=0;i<24;i++)for(M z=face[i];z;z&=z-1){
        M f=tri[low(z)];
        U q=byface[low(z)];
        for(M t=f;t;t&=t-1){
           int e=low(t);
           ne[e][i]|=q;
           for(int j:{A[e],B[e]}){vq[j]|=1U<<i;ng[j][i]|=q;}
        }
     }
   }
   long long record[7][12]={};
   bool prepare(U s,M e){
      used=s;support=e;len=0;forbidden=0;
      for(int i=0;i<3;i++){
         auto q=pairEdge[i][i+3]&e;
         if(popcount(q)==3)forbidden|=q;
      }
      setup();
      if(three){
         for(M z=three;z;z&=z-1)if(popcount(byface[low(z)]&s)>3)return false;
      }
      forced=group2=0;
      for(M z=e;z;z&=z-1){
         int i=low(z);U q=byedge[i]&s;
         q^=grow(q,ne[i]);
         if(!q)continue;
         if(q!=grow(q,ne[i]))return false;
         group2|=z&-z;
      }
      M one=e&~group2;
      notw=forbidden;
      M extra=0;
      for(M z=((1ULL<<54)-1)&~faces;z;z&=z-1){
          M t=tri[low(z)];
          if(!(t&(group2|forbidden)))extra|=t;
      }
      notw|=one&~extra;
      for(int i=0;i<6;i++){
         sizev[i]=0;M earlier=0;
         U q=vq[i]&s;
         while(q){
            U p=grow(q,ng[i]);q^=p;
            M t=0;
            for(U z=p;z;z&=z-1)t|=Q[low(z)];
            t&=inc[i];
            forced|=earlier&t;earlier|=t;
            int j=sizev[i]++;sector[i][j]=t;
         }
      }
      if(forced&notw)return false;
      for(int i=0;i<6;i++)for(int j=0;j<sizev[i];j++){
         M x=sector[i][j];dbl[i][j]=0;
         if(sizev[i]>1){
             if(popcount(x&forced)>2||popcount(x&~notw)<2)return false;
         }
      }
      for(int i=0;i<6;i++)for(M z=inc[i]&group2;z;z&=z-1){
         M b=z&-z;int count=0,l=-1;
         for(int j=0;j<sizev[i];j++)if(sector[i][j]&b)count++,l=j;
         if(count==1)dbl[i][l]|=b;
      }
      return true;
   }
   bool okay(M w,M t,int star){
       if(group2&~(w|t))return false;
       for(int i=0;i<6;i++){
          if(sizev[i]==1&&!(inc[i]&w))continue;
          for(int j=0;j<sizev[i];j++)
              if(popcount(w&sector[i][j])+popcount(w&dbl[i][j])!=2)return false;
       }
       return true;
   }
   int zero;string code;
   M nextTri[36]={},missing;
   long long fillCount=0;
   M pick=0;
   bool close(M w,M twice,int star,M edges,M need,M marked,M choices,M G){
       if(!need){
          fillCount++;
          if(!dual(used,edges,marked,twice,22)){
             cout<<"test "<<code<<" "<<used<<" "<<support<<" "<<w<<" "<<twice<<" "<<star<<" "<<edges<<" "<<G<<" "<<best<<"\n";record[zero][9]++;
          }
          return false;
       }
       if(popcount(G)>=11)return false;
       M t=~M(0);
       for(M r=need;r;r&=r-1){
          M q=choices&use[low(r)][0];
          if(!q)return false;
          if(popcount(q)<popcount(t))t=q;
       }
       for(;t;t&=t-1){
           M a=tri[low(t)];
           if(a&edges&~need)continue;
           M added=a&~edges;
           if(added&inactive[star])continue;
           bool bad=false;M b=marked|a;
           for(int i=0;i<3;i++){
               M h=pairEdge[i][i+3];
               if(popcount((edges|a)&h)>=3&&(b&h))bad=true;
           }
           if(bad)continue;
           M left=choices&~(t&-t);
           for(M z=a&need;z;z&=z-1)left&=~use[low(z)][0];
           if(close(w,twice,star,edges|a,need^a,b,left,G|(t&-t)))return true;
       }
       return false;
   }
   bool search(){
      auto &r=record[zero];
      int skip=0;for(int i=0;i<6;i++)if(!sizev[i])skip|=1<<i;
      for(auto [k,v]:sols){
        auto [w,t,star]=k;
        r[6]++;
        if(!eligible(w,t,star|skip))continue;
        r[7]++;
        M choices=((1ULL<<54)-1)&~faces;
        for(M z=((support&~w)|group2);z;z&=z-1)choices&=~use[low(z)][0];
        long long f=fillCount;
        if(close(w,t,star,support,w&~group2,w,choices,0)){
           r[10]++;return true;
        }
        r[8]+=fillCount-f;
      }
      return false;
   }
   bool walk(int k,M once,M twice,int star){
      M w=forced|(support&~(once|left[k]));
      if(w&(notw|inactive[star]))return false;
      if(group2&~(w|twice|left[k]))return false;
      if(k==len){
         if(!okay(w,twice,star))return false;
         return accept(w,twice,star);
      }
      int i=seq[k];
      for(int j=0;j<4;j++){
         M z=opt[i][j];int r=apex[i][j];
         if(((twice|forced)&z)||(r&star))continue;
         if(walk(k+1,once|z,twice|(z&once),star|r))return true;
      }
      return false;
   }
   bool accept(M w,M t,int star){
       combs++;sols[{w,t,star}]++;
       return false;
   }
   bool configs(U s,M e){
      for(int i=1;i<64;i++)inactive[i]=inactive[i&(i-1)]|inc[low(unsigned(i))];
      for(U z=s;z;z&=z-1){
          int i=low(z);seq[len++]=i;unique[i]=0;
          for(M t=Q[i];t;t&=t-1)if(popcount(byedge[low(t)]&s)==1)unique[i]|=t&-t;
      }
      sort(seq,seq+len,[&](int a,int b){return popcount(unique[a]&notw)>popcount(unique[b]&notw);});
      left[len]=0;
      for(int k=len-1;k>=0;k--)left[k]=left[k+1]|Q[seq[k]];
      combs=0;sols.clear();
      return walk(0,0,0,0);
   }
};
