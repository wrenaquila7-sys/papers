M chosen[6]={},switched=0;
int fanCount=0;
int wallMult[36]={};
bool testCost(U h,M D,M threefold){
    int R=2*(popcount(used)+popcount(h));
    if(R+fanCount<34||R<13)return true;
    if(R+fanCount!=popcount(All)+popcount(D)-popcount(unsigned(inactiveSet)))return true;
    for(int i=0;i<3;i++)if(popcount(D&pairEdge[i][i+3])>2)return true;
    cnt[6]++;
    M one=0,two=0;
    for(M t=D;t;t&=t-1){
       M z=use[low(t)][0];
       two|=one&z;one|=z;
    }
    M r2=multi;
    for(int i=0;i<6;i++)r2|=chosen[i];
    for(U z=h;z;z&=z-1){
       int i=low(z);r2|=face[i];
       if((Q[i]&~D)||(face[i]&~threefold))return true;
    }
    if((r2&~two))return true;
    int N[36],deg[36]={};
    for(int i=0;i<36;i++)N[i]=wallMult[i]+2*popcount(byedge[i]&used)+2*popcount(byedge[i]&h);
    for(M z=All;z;z&=z-1){
       int i=low(z);
       if((D>>i)&1){
          int k=3;
          M g=use[i][0]&(threefold|G);
          for(M r=use[i][0]&r2;r;r&=r-1)if(tri[low(r)]&~D)g|=r&-r;
          int r=popcount(g)+int((switched>>i)&1)+int((u0>>i)&1);
          deg[i]=max(k,r);
          if(N[i]<2*deg[i])return true;
       }else if(N[i]<3)return true;
    }
    cnt[7]++;
    for(U z=used;z;z&=z-1){
       int i=low(z);
       M cut=Q[i]&D;
       bool ok=false;
       for(M r=Q[i]&~cut;r;r&=r-1){
          int k=low(r);M b=(inc[A[k]]^inc[B[k]])&Q[i];
          if((b&~cut)==0)ok=true;
       }
       for(int j=0;j<4;j++)if(!(inc[(i/4+j)%6]&Q[i]&~cut))ok=true;
       if(!ok)return true;
    }
    cnt[8]++;
    int T=R+fanCount;
    for(int scale:{1,8}){
       int b=4*fanCount*scale,w[36]={};
       for(M z=All;z;z&=z-1){
          int i=low(z),k=deg[i];w[i]=N[i]*scale;
          b+=4*scale*k*(N[i]-k)/N[i];
       }
       if(exact(w,16*T*scale,b))return true;
    }
    cnt[9]++;
    if(dual(used,All,switched,D,60))return true;
    cnt[10]++;
    return false;
}
bool decide(U h,U left,M D,M r2,M full){
    if(!left)return testCost(h,D,full);
    int i=low(left);
    if(!decide(h,left&(left-1),D,r2,full))return false;
    if(face[i]&full)return true;
    for(int j=0;j<2;j++){
       M z=opt[i][j];
       if(z&D)continue;
       if(!decide(h|(1U<<i),left&(left-1),D|z,r2|face[i],full|(r2&face[i])))return false;
    }
    return true;
}
bool verify(M marked,M full,M spoke){
   cnt[4]++;
   if(dual(used,All,spoke,target,150))return true;
   cnt[5]++;
   switched=spoke;
   fill_n(wallMult,36,0);
   fanCount=3*popcount(G);
   for(M z=G;z;z&=z-1)for(M g=tri[low(z)];g;g&=g-1)wallMult[low(g)]+=5;
   for(int i=0;i<6;i++){
      fanCount+=popcount(chosen[i]);
      for(M z=chosen[i];z;z&=z-1){
          M t=tri[low(z)];
          for(M g=t;g;g&=g-1)wallMult[low(g)]+=1+((inc[i]>>low(g))&1);
      }
   }
   return decide(0,used,spoke|target,marked,full);
}
