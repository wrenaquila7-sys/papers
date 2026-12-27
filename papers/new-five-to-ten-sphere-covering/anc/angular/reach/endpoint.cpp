#include "core.h"
// At the right endpoint of the R interval every T_i is identically 1.
int main(int argc,char **argv) {
   assert(argc==4 && atoi(argv[1])==35);
   int m=atoi(argv[1]), N=atoi(argv[2]);
   double target=(I(361286)/10000).hi(), best=1e9;
   assert(N>0);
   if(atoi(argv[3]))target=37;
   I c[NT]={};
   for(int j=0;j<NT;j++)for(int i=0;i<NR;i++) c[j]+=I(co[i][j][0]);
   for(int a=0;a<N;a++){
       I t=part(a,N)/m;
       // Clip midpoint to [-1,1], bound variation by j^2.
       I x=t*(2*m)-1, u=std::max(-1.,std::min(1.,x.m)), y[NT], L=0;
       y[0]=1;y[1]=u;
       for(int j=2;j<NT;j++)y[j]=2*u*y[j-1]-y[j-2];
       for(int j=0;j<NT;j++)L+=c[j]*y[j].widen((x-u).mag()*j*j*1.0001);
       assert(L.lo()>0);
       I b=I(99999)/100000*2*wallis(t)/L;
       assert(std::isfinite(b.lo()));
       best=std::min(best,b.lo());
   }
   printf("n >= %d, N = %d, lower %.14g, target %.9g, %s\n",m,N,best,target,best>target?"PASS":"REFUSED");
   return !(best>target);
}
