LL liftstat[12]={};
using Int=__int128;
Int checkedmul(Int a,Int b){Int z;if(__builtin_mul_overflow(a,b,&z))throw 1;return z;}
Int checkedadd(Int a,Int b){Int z;if(__builtin_add_overflow(a,b,&z))throw 1;return z;}
struct Lift {
 static constexpr int cap=60;
 using Row=array<LL,cap>;
 int col[288],n=0;
 int code[cap],tree[6],gauge[6]={};
 int basis[8],which[cap];
 LL p[cap][8]={};
 vector<Row> a;
 void setup(){
    fill(which,which+cap,-1);
    fill(col,col+288,-1);
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
       if(!i){
          tree[j]=n;gauge[j]=E[i][j].q[0];basis[j-1]=n;which[n]=j-1;
       }
       for(int v=0;v<8;v++)if(E[i][j].m>>v&1){
          int z=i*48+j*8+v;
          code[n]=z;col[z]=n++;
       }
    }
    assert(n==T+6);
    int k=5;
    M span=1;
    for(int i=0;i<n;i++)if(which[i]<0){
       int c=code[i],v=(c%8)^gauge[c/48]^gauge[c/8%6];
       if(!(span>>v&1)){
          span|=permuted[span][v];
          basis[k]=i;which[i]=k++;
       }
    }
    assert(k==8);
 }
 void faceeq(int f){
    int y=f%8,x=f/8%8,m=f/64;
    int i=countr_zero(M(m));m&=m-1;
    int j=countr_zero(M(m));m&=m-1;
    int k=countr_zero(M(m));assert(i<j&&j<k&&k<6);
    int u=col[i*48+j*8+x],v=col[i*48+k*8+y],w=col[j*48+k*8+(x^y)];
    assert(u>=0&&v>=0&&w>=0);
    Row t{};t[u]=1;t[v]=-1;t[w]=1;
    a.push_back(t);
 }
 bool solve(){
    // Basis edges independent even modulo two in the actual shift and period frame.
    int k=0,piv[cap];
    for(int i=0;i<n;i++)if(which[i]<0){
       int b=k;
       while(b<a.size()&&!a[b][i])b++;
       if(b==a.size()){liftstat[0]++;return false;}
       swap(a[k],a[b]);piv[i]=k;
       for(int j=0;j<a.size();j++)if(j!=k&&a[j][i]){
          LL g=0,u=a[k][i],v=a[j][i];
          for(int h=0;h<n;h++){
             LL x=u*a[j][h]-v*a[k][h];a[j][h]=x;
             g=gcd(g,x);
          }
          for(int h=0;h<n;h++){
             if(g>1)a[j][h]/=g;
             assert(abs(a[j][h])<=100000000);
          }
       }
       k++;
    }
    for(int j=k;j<a.size();j++)for(int i=0;i<n;i++)if(a[j][i]){
       liftstat[1]++;return false;
    }
    LL lcm0=1;
    for(int i=0;i<n;i++)if(which[i]<0){
       assert(abs(a[piv[i]][i])<=1000);
       lcm0=lcm(lcm0,abs(a[piv[i]][i]));
       assert(lcm0<=10000);
    }
    for(int i=0;i<n;i++){
       auto &q=p[i];
       for(int j=0;j<8;j++){
          LL t=which[i]>=0?(which[i]==j?lcm0:0):-a[piv[i]][basis[j]]*(lcm0/a[piv[i]][i]);
          int c=code[basis[j]],r=c/48,s=c/8%6;
          if(r)q[r-1]-=t;
          q[s-1]+=t;
          if(j>=5)q[j]+=t;
       }
       int c=code[i],r=c/48,s=c/8%6;
       for(int j=0;j<5;j++)assert(q[j]==lcm0*((s==j+1)-(r==j+1)));
       for(LL t:q)assert(abs(t)<=1000000);
    }
    LL G[8][8]={};
    for(int i=0;i<n;i++)for(int j=0;j<8;j++)for(int k=0;k<8;k++)
       G[j][k]+=p[i][j]*p[i][k]*degree[code[i]];
    Int D[256];D[0]=1;
    for(int m=1;m<256;m++){
       int i=popcount(M(m))-1,sgn=i&1?-1:1;
       Int v=0;
       for(int l=m;l;l&=l-1){
          int j=countr_zero(M(l));
          v=checkedadd(v,checkedmul(D[m^(1<<j)],sgn*G[i][j]));sgn=-sgn;
       }
       D[m]=v;
    }
    assert(D[31]>0&&D[255]>0);
    Int c=16*T*lcm0*lcm0;
    Int x=checkedmul(27*36864,D[255]),y=checkedmul(checkedmul(checkedmul(checkedmul(125,D[31]),c),c),c);
#ifdef NEG
    x=checkedmul(27*36863,D[255]);
    if(x<y){cout<<"FAIL T="<<T<<endl;exit(3);}
#endif
    liftstat[2]++;
    if(x==y){assert(T==36);liftstat[3]++;}
    if(x<y)liftstat[4]++;
    if(x<=y&&liftstat[3]+liftstat[4]<=2){
       cout<<"residual "<<T<<" "<<lcm0<<" "<<double(x)/double(y)<<endl;
    }
    return x<=y;
 }
 int *degree;
};
