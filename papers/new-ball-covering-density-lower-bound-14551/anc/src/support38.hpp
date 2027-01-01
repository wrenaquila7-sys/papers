
#pragma once
// Included in Proof37 after Lift. Each support c in this array has
// multi-affine interpolation <= 0 on every feasible point of the box.
// Floating point is used only to choose multipliers. No such multiplier
// is used without checking all corner inequalities with integers.
inline Z tries38=0,found38=0,ordered38=0,face38=0;
struct Support38{
 static constexpr int extras=12,nmax=extras+2,mmax=64+nmax;
 int size=1;
 Z c[1+extras][64];
 bool face=false;
 void order(const Box&b,int i,int j){
    // s_i <= s_j
    if(b.r[i]<=b.l[j])return;
    assert(size<=extras);
    for(int k=0;k<64;k++)c[size][k]=((k>>i&1)?b.r[i]:b.l[i])-((k>>j&1)?b.r[j]:b.l[j]);
    ++size;
 }
 void threshold(const Box&b,int tag,bool strong){
    // z is a longest side. Write q=the threshold.
    // A implies (z-2q) sqrt(xy)-q(x+y-z)<=0.
    // I implies the reverse if all sides are inside the A support.
    int u[3];for(int i=0;i<3;i++)u[i]=inc[tag][i]^1;
    for(int h:u)if(b.l[h]<low||b.r[h]>high)return;
    if(b.x[u[0]]>b.x[u[2]])swap(u[0],u[2]);
    if(b.x[u[1]]>b.x[u[2]])swap(u[1],u[2]);
    int i=u[0],j=u[1],h=u[2];
    if(!strong&&b.l[h]<max(b.r[i],b.r[j]))return;
    I q=rat(Domain38::threshold,1000);
    if(b.l[h]<(2*q).r)return;
    I t=root(one(b.x[j])/one(b.x[i]));
    Z v[8],best=INT64_MIN;
    for(int k=0;k<8;k++){
       I x=one((k&1)?b.r[i]:b.l[i]);
       I y=one((k&2)?b.r[j]:b.l[j]);
       I z=one((k&4)?b.r[h]:b.l[h]);
       if(strong)v[k]=((z-2*q)*root(x*y)-q*(x+y-z)).l;
       else v[k]=(q*(x+y-z)-(z-2*q)*part(t*x+y/t,2)).l;
       best=max(best,v[k]);
    }
    if(best<=0)return;
    assert(size<=extras);
    for(int k=0;k<64;k++)c[size][k]=v[(k>>i&1)+2*(k>>j&1)+4*(k>>h&1)];
    ++size;face=true;
 }
 void setup(const Box&b,int kind,unsigned masks,int mask){
    if(kind<=1){
      for(int j=kind?3:0;j<4;j++)if(masks&(1u<<(mask^(1<<j))))threshold(b,j,mask>>j&1);
    }
    if(kind==0){order(b,0,1);order(b,0,2);}
    if(kind==1){order(b,0,2);order(b,2,5);}
    if(kind!=1)for(int i=3;i<6;i++)order(b,2,i);
 }
 // Solve approximately max y subject to
 // y - c[k] dot x <= r[k] - m, 0<=x_j<=32, y>=0.
 // If successful, any nonnegative vector may be returned.
 bool guess(const Z*r,Z*w)const{
    int n=size+1,m=64+size;
    assert(n<=nmax&&m<=mmax);
    double T[mmax+1][nmax+1]{};
    int row[mmax],col[nmax];
    double offset=double(*min_element(r,r+64))/Q;
    for(int k=0;k<64;k++){
       for(int j=0;j<size;j++)T[k][j]=-double(c[j][k])/Q;
       T[k][size]=1.;T[k][n]=double(r[k])/Q-offset;
    }
    for(int j=0;j<size;j++){T[64+j][j]=1.;T[64+j][n]=32.;}
    T[m][size]=-1.;
    for(int i=0;i<m;i++)row[i]=n+i;
    for(int j=0;j<n;j++)col[j]=j;
    for(int step=0;step<50;step++){
       int j=0;for(int l=1;l<n;l++)if(T[m][l]<T[m][j])j=l;
       if(T[m][j]>=-1.e-12)break;
       int i=-1;
       for(int k=0;k<m;k++)if(T[k][j]>1.e-12&&(i==-1||T[k][n]*T[i][j]<T[i][n]*T[k][j]))i=k;
       if(i<0)return false;
       double f=1./T[i][j];
       T[i][j]=1.;
       for(int h=0;h<=n;h++)T[i][h]*=f;
       for(int k=0;k<=m;k++)if(k!=i){
          double a=T[k][j];T[k][j]=0.;
          for(int h=0;h<=n;h++)T[k][h]-=a*T[i][h];
       }
       swap(row[i],col[j]);
    }
    if(T[m][n]+offset<=0)return false;
    fill(w,w+size,0);
    for(int k=0;k<m;k++)if(row[k]<size){
       double y=T[k][n];
       if(!(y>=-1.e-6&&y<=33.))return false;
       w[row[k]]=llround(max(0.,y)*Q);
    }
    return true;
 }
 bool certify(const Z*r,const Z*p){
    if(size<=1)return false;
    ++tries38;copy(p,p+64,c[0]);
    Z w[nmax];
    if(!guess(r,w))return false;
    for(int j=1;j<size;j++)assert(w[j]>=0&&w[j]<=33*Q);
    Lift L;
    for(int k=0;k<64;k++){
       Z z=r[k];for(int j=1;j<size;j++)z+=fm(w[j],c[j][k]);
       if(!L.add(z,p[k]))return false;
    }
    ++found38;if(face)++face38;else ++ordered38;
    return true;
 }
};
