struct Top:ChainTest{
   // 0 all small, 1 big bounded, 2 horizontal cylinder, 3 transverse cylinder, 4 rank two
   int kind(U S){
      int type=0,d[24]={};
      while(popcount(S)>=5){
         U G=S,seen=S&-S,go=seen;
         int p=0;bool full=false;
         while(go){
            int i=low(go);go&=go-1;
            for(U r=adj[i]&G;r;r&=r-1){
               int j=low(r),b=d[i]+diff[i][j];
               if(seen>>j&1){
                  int u=b-d[j];
                  if(u){
                     if(!p)p=u;
                     else{
                        auto x=[](int a){return ((a+64)&127)-64;};
                        if(x(u)*p!=x(p)*u)return 4;
                        p=gcd(p,u);
                     }
                  }
               }else {seen|=1<<j;go|=1<<j;d[j]=b;}
            }
         }
         S^=seen;
         if(popcount(seen)<5)continue;
         int vertex[6][24]={},l[6]={},n=0;
         auto push=[&](int i,int r){
            if(p){
                int x=((p+64)&127)-64, y=(p-x)/128;
                int a=((r+64)&127)-64, b=(r-a)/128;
                if(y){int m=(b-b%abs(y))/y;if(b-m*y<0)m-=(y<0?-1:1);a-=m*x;b-=m*y;}
                else a=(a%abs(x)+abs(x))%abs(x);
                assert(abs(a)<2000);r=a+4096*b;
            }
            for(int j=0;j<l[i];j++)if(vertex[i][j]==r)return;
            vertex[i][l[i]++]=r;n++;
         };
         for(U z=seen;z;z&=z-1){
            int i=low(z),a=i/4;
            push(a,d[i]);
            for(M t=inc[a]&Q[i];t;t&=t-1){
               int k=low(t);assert(A[k]==a);push(B[k],d[i]+dx[k]+128*dy[k]);
            }
         }
         if(n>=(p?6:8))type=max(type,!p?1:abs(p)<64?2:3);
      }
      return type;
   }
};
