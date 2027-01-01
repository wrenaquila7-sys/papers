using I=__int128_t;
using V=long long;
struct Entry{V a,b;};
V reduce(I a,V d){
   I y=a/d;
   assert(a==y*d && y>-(I(1)<<54) && y<(I(1)<<54));
   return V(y);
}
// Fraction-free Hermitian elimination with w^2=-t.
// The elimination order is 1,...,n-1,0 if the matrix includes the height.
V minors(Entry (&a)[N][N],int m,V t,V&penult){
    V d=1;assert(0<=t&&t<=4096);
    for(int k=0;k<m;k++){
       auto [r,u]=a[k][k];assert(u==0);
       if(k+1==m){penult=d;return r;}
       assert(r>0);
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
void estimate(){
    int T=tower.size();assert(T<=n*(n-2)&&n>=3&&n<=6);
    int a[N][N]={};
    for(auto&x:tower)for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
        int r=x.v[i]-1,s=x.v[j]-1,t=x.w[i]-x.w[j];
        if(r==s){a[n-1][n-1]+=t*t;continue;}
        if(r>=0){a[r][r]++;a[r][n-1]+=t;}
        if(s>=0){a[s][s]++;a[s][n-1]-=t;}
        if(r>=0&&s>=0)a[min(r,s)][max(r,s)]--;
        a[n-1][n-1]+=t*t;
    }
    Entry b[N][N];
    for(int i=0;i<n;i++)for(int j=i;j<n;j++)b[i][j]={a[i][j],0};
    V D,F=minors(b,n,0,D);
    assert(D>0&&F>0);
    I p=I(500)*T*T*T*D,q=I(27)*(n-2)*(n-2)*F;
    I t=(p+q-1)/q;assert(0<t&&t<=4096);
    for(int i=0;i<n-1;i++)for(int j=i;j<n-1;j++)b[i][j]={a[i][j],j==i+1};
    V y=minors(b,n-1,t,D);
    assert(y>=0);
    if(!y&&p==q*t){assert(n<=4&&T==3*(n-2));eq[T]++;}
}
