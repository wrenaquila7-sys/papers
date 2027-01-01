long long immediate;
bool basic_test(U h,U d){
   Entry a[N][N]={};
   int B=1024*N;
   for(U z=h|rim;z;z&=z-1){
      int b=countr_zero(z),i=b/8,j=1+b%8;
      int k=(rim>>b&1)?2:(d>>b&1)?3:0;
      int w=max({3,2*k,weight[b]+(k==2?4:0)});
      if(k)B+=1024*k*(w-k)/w;
      if(i){a[i-1][i-1].a+=w;a[i-1][j-1].a-=w;}
      a[j-1][j-1].a+=w;
   }
   for(int i=0;i<N-2;i++)a[i][i+1].b=1;
   V t=0,u;
   int m=popcount(h^d);
   for(int x=0;x<=m;x++){
      I T=N+R+x;
      I p=I(500)*T*T*T*1024,q=I(27)*RR*(B+2560*x);
      t=max(t,V((p+q-1)/q));
   }
   if(minors(a,N-1,t,u)<=0)return false;
   immediate++;
   return true;
}
