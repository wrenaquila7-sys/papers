// X rows list d shift variables and 3 lattice variables.
// Check sum_e w_e |X_e|^2 <= cost against W^2 > 36864/125, using the Schur determinant.
#ifdef NDEBUG
#error Replay requires assertions
#endif
using I=__int128;
I mul(I a,I b){
   I r; if(__builtin_mul_overflow(a,b,&r))throw 1;
   return r;
}
I add(I a,I b){
   I r;if(__builtin_add_overflow(a,b,&r))throw 1;
   return r;
}
long long cert[8]={};
struct Matrix{
  int d;
  long long g[8][8]={},cost=0;
  void put(int i,int j,V v,int w){
    if(!w)return;
    assert(w>-100000000&&w<100000000);
    assert(i>=0&&i<=d&&j>=0&&j<=d);
    int c[8]={};
    if(i)c[i-1]--;
    if(j)c[j-1]++;
    c[d]=x(v);c[d+1]=y(v);c[d+2]=z(v);
    for(int a=0;a<d+3;a++)if(c[a])for(int b=0;b<d+3;b++)
       g[a][b]+=(long long)c[a]*c[b]*w;
  }
  // D[mask] is the minor on the first popcount(mask) rows and the columns in mask.
  bool check(bool *equal=nullptr,int denom=1)const{
    if(!cost)return false;
    assert(cost>0 && d>=0 && d<=5 && denom>0);
    int n=d+3;
    I D[256];D[0]=1;
    for(int m=1;m<1<<n;m++){
       int f=__builtin_popcount(m)-1;
       I a=0;int sign=1;
       for(int k=m;k;k&=k-1){
          int b=__builtin_ctz(k);
          if(g[f][b])a=add(a,mul(D[m^(1<<b)],sign*g[f][b]));
          sign=-sign;
       }
       D[m]=(f&1)?mul(a,-1):a;
    }
    for(int j=1;j<=n;j++)if(D[(1<<j)-1]<=0)return false;
    I t=D[(1<<d)-1];if(t<=0)return false;
    int C=36864;
#ifdef NEG
    if(equal)C=36863;
#endif
    I a=mul(27*C,D[(1<<n)-1]),b=mul(mul(mul(mul(125LL*denom,t),cost),cost),cost);
    // Only a complete uniform tetrahedron comparison may use equality.
    if(!equal&&a==b)return false;
    if(equal)*equal=(a==b);
    if(a>=b){cert[d]++;return true;}
    return false;
  }
};
int weight(double f){
  return (f>=0&&f<1000000)?(int)round(f):0;
}
