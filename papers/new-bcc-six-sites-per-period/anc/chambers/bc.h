#include "support.h"
#include "cmp.h"
struct Work:Test{
   M faces[256]={},by[45]={},qa=0,E=0,forced=0,tf=0,trace=0;
   void basics(Desc &b){
       setUp(b);
       assert(q<64);
       for(int i=0;i<n;i++){
          auto [a,b,l]=this->a[i];
          if(a)row[i][a-1]=-1;
          row[i][b-1]=1;
          row[i][5]=X(l);row[i][6]=Y(l);
       }
       for(int i=n;i<n+6-b.n;i++)row[i][i-n+b.n-1]=1;
       for(int k=0;k<q;k++){
          FOR(t,Q[k])by[lo(t)]|=bit(k);
          for(int j=0;j<m;j++)if(!(F[j]&~Q[k]))faces[j]|=bit(k);
       }
       qa=bit(q)-1;E=bit(n+6-b.n)-1;
       for(int i=0;i<n;i++)if(pc(by[i])==1)forced|=by[i];
       trace=qa;
       for(;;){
          M v=trace;for(int i=0;i<m;i++)if(pc(faces[i]&trace)==1)trace&=~faces[i];
          if(v==trace)break;
       }
   }
};
