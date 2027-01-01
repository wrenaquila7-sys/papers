using I=__int128_t;
I mul(I a,I b){I v;if(__builtin_mul_overflow(a,b,&v))throw 1;return v;}
I add(I a,I b){I v;if(__builtin_add_overflow(a,b,&v))throw 1;return v;}
struct Test:Part{
 M extra[64]={};
 int row[45][7]={};
 M odd=0;
 long long probes=0,attempts=0,proofs=0;
 M cone[6]={};
 bool exact(const int *w,int C,int B,int e=-1,int x=0,int y=0){
    // h^2 coefficient B/4. Can raise to C/12 at price 4 per unit.
    attempts++;
    if(C<=0||B<0)return false;
    long long g[7][7]={};
    for(int k=0;k<45;k++)if(w[k]){
      assert(w[k]>0&&w[k]<=1000000);
      for(int i=0;i<7;i++)if(row[k][i])for(int j=0;j<7;j++)g[i][j]+=w[k]*row[k][i]*row[k][j];
    }
    if(e>=0){
       assert(abs(x)<10000000&&abs(y)<10000000);
       for(int i=0;i<7;i++){
          int u=row[e][i];
          g[i][5]+=u*x;g[5][i]+=u*x;g[i][6]+=u*y;g[6][i]+=u*y;
       }
    }
    I D[128];D[0]=1;
    try{
       for(int m=1;m<128;m++){
           int f=popcount(unsigned(m))-1;
           I d=0;int sign=f&1?-1:1;
           for(int r=m;r;r&=r-1,sign=-sign){
              int k=lo(unsigned(r));
              if(g[f][k])d=add(d,mul(D[m^(1<<k)],sign*g[f][k]));
           }
           D[m]=d;
       }
       if(D[31]<=0||D[127]<=0)return false;
       bool ok;
       if(3LL*B<=C){
          I a=C-B;
          ok=mul(36*1024,D[127])>mul(mul(125*a,a),D[31]);
       }else{
          ok=mul(36*1024LL*27*B,D[127])>mul(mul(mul(500*I(C),C),C),D[31]);
       }
       if(ok)proofs++;
       return ok;
    }catch(int){return false;}
 }
 #include "cone.h"
 bool flat(M S){
    int w[45]={};
    for(M r=S;r;r&=r-1)for(M t=Q[lo(r)];t;t&=t-1)w[lo(t)]++;
    return exact(w,16*popcount(S),3*popcount(S));
 }
 double best=1e6;
 bool dual(M S,M E,M u=0,M d=0,int it=28){
    probes++;best=1e6;
    double a[64]={},b[45]={};
    for(M z=S;z;z&=z-1)a[lo(z)]=1;
    for(M z=E;z;z&=z-1)b[lo(z)]=0.35;
    for(int iter=0;iter<it;iter++){
       double w[45]={},t0[45]={},v0[45]={},g[7][7]={},y[7][7]={};
       double c=0,rho=0,u0=0,v=0;
       for(M z=S;z;z&=z-1){
         int i=lo(z);if(odd>>i&1)c+=16*a[i];else c+=8*a[i],v+=8*a[i];
         for(M t=Q[i];t;t&=t-1)w[lo(t)]+=a[i];
         FOR(u0b,extra[i])w[lo(u0b)]+=a[i];
       }
       for(M z=E;z;z&=z-1){
          int i=lo(z);w[i]+=b[i];
          if(u>>i&1)c+=b[i],u0+=b[i],v+=b[i];
          else if(d>>i&1)c+=3*b[i],v+=b[i];
          else c+=4*b[i];
          for(int j=0;j<7;j++)if(row[i][j])for(int k=0;k<=j;k++)g[j][k]+=row[i][j]*row[i][k]*w[i];
       }
       double delta=0;
       FOR(z,S){
          int i=lo(z);assert(!(odd>>i&1));
          FOR(t,extra[i])v0[lo(t)]+=2*a[i];
          t0[lo(Q[i]^extra[i])]+=a[i];
       }
       FOR(z,E){
          int i=lo(z);
          if((u|d)>>i&1)v0[i]+=b[i];
          else t0[i]+=b[i];
          double f=t0[i]+v0[i];
          if(f>0){
            delta+=v0[i]*t0[i]/f;
            t0[i]/=f;v0[i]/=f;
          }
       }
       c-=delta;v+=delta;
       double det=1;
       for(int k=0;k<7;k++){
          if(g[k][k]<=1e-14)return false;
          y[k][k]=1;
          if(k>=5)det*=g[k][k];
          for(int h=k+1;h<7;h++){
             double f=g[h][k]/g[k][k];
             for(int l=h;l<7;l++)g[l][h]-=f*g[l][k];
             for(int l=0;l<=k;l++)y[h][l]-=f*y[k][l];
          }
       }
       if(u0>1e-12){
          double lo=0,hi=1;
          for(int i=0;i<24;i++){
             double r=(lo+hi)*.5;
             if(r*(c+2*u0*r+v*r*r)>2*(1-r*r)*(u0+v*r))hi=r;
             else lo=r;
          }
          rho=(lo+hi)/2;
       }
       double r=rho,C=c+2*u0*r+v*r*r;
       double val=C*sqrt((1-r*r)/det);
       best=min(best,val);
       bool geotest=cone[0]&&iter>=24&&(iter==32||iter==96||iter==240||iter+1==it);
       if(geotest||val<17.169||(val<17.174&&iter+1==it)){
          for(int scale:{32,256,2048,8192}){
             int wt[45]={},t1[45]={},v1[45]={},A=0,B=0,U0=0;
             auto quant=[&](double x){return int(clamp(round(x*scale*16/C),0.,4096.));};
             for(M z=S;z;z&=z-1){
                int i=lo(z),k=quant(a[i]);A+=16*k;if(!(odd>>i&1))B+=8*k;
                for(M t=Q[i];t;t&=t-1)wt[lo(t)]+=k;
                FOR(u0b,extra[i])wt[lo(u0b)]+=k,v1[lo(u0b)]+=2*k;
                t1[lo(Q[i]^extra[i])]+=k;
             }
             for(M z=E;z;z&=z-1){
                int i=lo(z),k=quant(b[i]);A+=4*k;wt[i]+=k;
                if(u>>i&1)B+=k,U0+=k,A-=2*k;
                else if(d>>i&1)B+=k;
                if((u|d)>>i&1)v1[i]+=k;else t1[i]+=k;
                if(v1[i]+t1[i])B+=1LL*v1[i]*t1[i]/(v1[i]+t1[i]);
             }
             if(U0){
                int Z=int(clamp(round(U0/max(.000001,r)),1.,1000000.));
                B+=Z;A+=Z+int((1LL*U0*U0+Z-1)/Z);
             }
             if(exact(wt,A,B))return true;
             if(geotest&&estimate(wt,A,B))return true;
          }
       }
       double f[45]={},peak=0;
       for(M z=E;z;z&=z-1){
          int i=lo(z);
          for(int k=5;k<7;k++){
             double l=0;for(int j=0;j<=k;j++)l+=y[k][j]*row[i][j];
             f[i]+=l*l/g[k][k]*C/2;
          }
          double l=(u|d)>>i&1?t0[i]:v0[i];
          double p=f[i]/(((u>>i&1)?(1+r)*(1+r):(d>>i&1)?3+r*r:4)-(1-r*r)*l*l);
          peak=max(peak,p);b[i]*=max(.01,p);
       }
       for(M z=S;z;z&=z-1){
          int i=lo(z);double m=0;
          for(M t=Q[i];t;t&=t-1)m+=f[lo(t)];
          double l=v0[lo(Q[i]^extra[i])],loss=l*l;
          FOR(u0b,extra[i]){m+=f[lo(u0b)];l=t0[lo(u0b)];loss+=2*l*l;}
          double p=m/(8+8*r*r-(1-r*r)*loss);peak=max(peak,p);
          a[i]*=max(.01,p);
       }
       if(!cone[0]&&val>17.174*peak)return false;
    }
    return false;
 }
};
