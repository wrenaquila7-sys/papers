using I=__int128_t;
using V=long long;
struct Entry{V a,b;};
V reduce(I a,V d){
   I y=a/d;
   assert(a==y*d);if(y<=-(I(1)<<54)||y>=(I(1)<<54))throw 1;
   return V(y);
}
// Fraction-free Hermitian elimination with w^2=-t.
// The elimination order is 1,...,n-1,0 if the matrix includes the height.
V minors(Entry (&a)[N][N],int m,V t,V&penult){
    V d=1;assert(0<=t&&t<=4096);
    for(int k=0;k<m;k++){
       auto [r,u]=a[k][k];assert(u==0);
       if(k+1==m){penult=d;return r;}
       if(r<=0)return -1;
       for(int i=k+1;i<m;i++){
          auto [x,y]=a[k][i];
          for(int j=i;j<m;j++){
             auto [z,v]=a[k][j];
             auto [p,q]=a[i][j];
             a[i][j]={reduce(I(r)*p-I(x)*z-I(y)*v*t,d),
                       reduce(I(r)*q-I(x)*v+I(y)*z,d)};
          }
       }
       d=r;
    }
    abort();
}
