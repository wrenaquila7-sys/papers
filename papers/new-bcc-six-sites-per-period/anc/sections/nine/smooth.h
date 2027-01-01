bool balance(){
    struct Atom{int t,m,k;double a;};
    vector<Atom> W;
    for(int t=0;t<L.size();t++)for(int m=3;m<16;m++){
       int k=popcount(unsigned(m));
       if(k>=2)W.push_back({t,m,k*k,1./L.size()/11});
    }
    assert(L.size()<=40);
    double gain=1,old=1e5;
    for(int it=1;it<=1200;it++){
       double p[64][16]={},A[N][N]={},u[N]={},cost=0;
       for(auto [t,m,k,a]:W)p[t][m]=a/k,cost+=a;
       for(int t=0;t<L.size();t++){
          auto x=L[t];
          for(int i=0;i<4;i++)for(int j=0;j<i;j++){
              int e=(1<<i)|(1<<j);
              double w=p[t][e]+p[t][15];
              for(int b=15^e;b;b&=b-1)w+=p[t][e|(b&-b)];
              int r=x.v[i]-1,s=x.v[j]-1,d=x.b[i]-x.b[j];
              if(r>=0){
                A[r][r]+=w;A[r][N-1]+=d*w;A[N-1][r]+=d*w;
                if(s>=0)A[r][s]-=w,A[s][r]-=w;
              }
              if(s>=0)A[s][s]+=w,A[s][N-1]-=d*w,A[N-1][s]-=d*w;
              A[N-1][N-1]+=d*d*w;
          }
       }
       for(int i=0;i<N-1;i++){
          if(!(A[i][i]>1e-14))return false;
          for(int j=i+1;j<N;j++){
             A[j][i]/=A[i][i];
             for(int k=i+1;k<N;k++)A[j][k]-=A[j][i]*A[i][k];
          }
       }
       for(int i=N-2;i>=0;i--){
          double x=A[i][N-1];for(int j=i+1;j<N-1;j++)x+=A[i][j]*u[j+1];
          u[i+1]=-x/A[i][i];
       }
       double B=A[N-1][N-1];
       if(!(B>1e-12))return false;

       constexpr int n=N-1;
       double inv[n][n]={},q[n][n]={},M[N][N]={};
       for(int j=0;j<n;j++){
          for(int i=0;i<n;i++){
             inv[i][j]=(i==j);
             for(int b=0;b<i;b++)inv[i][j]-=A[i][b]*inv[b][j];
          }
          for(int i=n-1;i>=0;i--){
             for(int b=i+1;b<n;b++)inv[i][j]-=A[i][b]*inv[b][j];
             inv[i][j]/=A[i][i];
          }
       }
       for(int i=0;i<n;i++)for(int j=0;j<n;j++)
          q[i][j]=(j?inv[i][j-1]:0)-(j+1==n?0:inv[i][j+1]);
       int degree=it<24?4:(it<64?5:(it<130?6:(it<330?7:(it<650?8:10))));
       double eig=1;
       for(int exp=1;exp<=degree;exp++){
           double h[n][n]={},r=0;
           for(int i=0;i<n;i++)for(int a=0;a<n;a++)for(int j=0;j<n;j++)h[i][j]+=q[i][a]*q[a][j];
           for(int i=0;i<n;i++)r+=h[i][i];
           if(!(abs(r)>.01))return false;
           r*=.5;
           eig*=pow(abs(r),1./(1<<exp));
           for(int i=0;i<n;i++)for(int j=0;j<n;j++)q[i][j]=h[i][j]/r;
       }
       for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int a=0;a<n;a++)
           M[i+1][j+1]+=q[i][a]*inv[a][j];
       auto valH=[&](int i,int j){return M[i][i]+M[j][j]-M[i][j]-M[j][i];};
       double val=cost*cost*cost*500*eig*eig/(4096*27*RR*B);
       if(val<1.002&&(it%12==0||val<.997)){
          for(int d0:{1100,2700,-2200,5100,-5100}){
             int k=abs(d0);C=0;memset(g,0,sizeof g);if(d0<0)for(auto x:L)put(x,15,1);
             for(auto [t,m,d,a]:W){
                 double copies=k*a/(d*cost)+.5;assert(0<=copies&&copies<=k+1);int q=int(copies);
                 if(q)put(L[t],m,q);
             }
             double h[N][N]={};
             for(int i=0;i<N;i++)for(int j=0;j<N;j++)h[i][j]=g[i][j];
             bool valid=true;
             for(int i=0;i<N-1;i++){
                 if(h[i][i]<1e-9){valid=false;break;}
                 for(int j=i+1;j<N;j++){
                    double x=h[j][i]/h[i][i];
                    for(int l=i+1;l<N;l++)h[j][l]-=x*h[i][l];
                 }
             }
             if(!valid||h[N-1][N-1]<1e-10)continue;
             double t=ceil(500.*C*C*C/(4096.*27*RR*h[N-1][N-1]));
             if(t<1000000&&t>=1&&exact(int(t))){
                imax=max<long long>(imax,it);proved++;return true;
             }
          }
       }
       if(val>old*1.00001)gain=max(.002,gain*.64);
       else gain=min(1.,gain*1.03);
       old=val;
       double H=0,ox[64][16]={},oy[64][16]={};
       for(int t=0;t<L.size();t++){
           auto x=L[t];
           for(int i=0;i<4;i++)for(int j=0;j<i;j++){
               double d=u[x.v[i]]-u[x.v[j]]+x.b[i]-x.b[j],v=d*d,w=max(0.,valH(x.v[i],x.v[j]));
               int e=(1<<i)|(1<<j);
               ox[t][e]=w;oy[t][e]=v;ox[t][15]+=w;oy[t][15]+=v;
               for(int b=15^e;b;b&=b-1)ox[t][e|(b&-b)]+=w,oy[t][e|(b&-b)]+=v;
           }
       }
       for(auto [t,m,k,a]:W)H+=ox[t][m]*(a/k);
       if(!(H>0))return false;
       for(auto &[t,m,k,a]:W){
          double r=(2*ox[t][m]/H+oy[t][m]/B)*cost/(3*k);
          a=max(1e-9,a*(1.+gain*(r-1)));
       }
    }
    return false;
 }
