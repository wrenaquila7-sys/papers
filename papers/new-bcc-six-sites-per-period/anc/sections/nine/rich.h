bool rich(){
    struct Atom{int t,m,k;double a;};
    vector<Atom> W;

    struct Quad{int u[4],k;};
    vector<Quad> coef;
    for(int m=1;m<81;m++){
       int k=0,n=0,y=m;bool has=false;
       Quad z{};
       for(int j=0;j<4;j++){
           z.u[j]=y%3;y/=3;has|=z.u[j]==1;n+=z.u[j]>0;k+=z.u[j];
       }
       if(!has||n<2)continue;
       z.k=k*k;coef.push_back(z);
    }
    for(int t=0;t<L.size();t++)for(int m=0;m<coef.size();m++){
       int k=coef[m].k;W.push_back({t,m,k,1./L.size()/coef.size()});
    }
    assert(L.size()<=40);
    double gain=1,old=1e5;
    for(int it=1;it<=2000;it++){
       double p[64][4][4]={},A[N][N]={},u[N]={},cost=0;
       for(auto [t,m,k,a]:W){
          auto z=coef[m];cost+=a;
          for(int i=0;i<4;i++)for(int j=0;j<i;j++)p[t][i][j]+=z.u[i]*z.u[j]*(a/k);
       }
       for(int t=0;t<L.size();t++){
          auto x=L[t];
          for(int i=0;i<4;i++)for(int j=0;j<i;j++){
              double w=p[t][i][j];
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
          for(int d0:{2600,4900,6700}){
             int k=abs(d0);C=0;memset(g,0,sizeof g);if(d0<0)for(auto x:L)put(x,15,1);
             for(auto [t,m,d,a]:W){
                 double copies=k*a/(d*cost)+.5;assert(0<=copies&&copies<=k+1);int q=int(copies);
                 if(q){
                   auto z=coef[m];auto x=L[t];C+=q*d;
                   for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(z.u[i]&&z.u[j]){
                      int v[N]={};
                      if(x.v[i])v[x.v[i]-1]++;
                      if(x.v[j])v[x.v[j]-1]--;
                      v[N-1]=x.b[i]-x.b[j];
                      for(int a=0;a<N;a++)if(v[a])for(int b=0;b<N;b++)if(v[b])
                          g[a][b]+=v[a]*v[b]*q*z.u[i]*z.u[j];
                   }
                 }
             }
             if(C<1||C>8192)continue;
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

       double ox[64][4][4]={},oy[64][4][4]={};
       for(int t=0;t<L.size();t++){
           auto x=L[t];
           for(int i=0;i<4;i++)for(int j=0;j<i;j++){
               double d=u[x.v[i]]-u[x.v[j]]+x.b[i]-x.b[j];
               oy[t][i][j]=d*d;ox[t][i][j]=max(0.,valH(x.v[i],x.v[j]));
           }
       }
       for(auto &[t,m,k,a]:W){
          auto z=coef[m];double r=0;
          for(int i=0;i<4;i++)for(int j=0;j<i;j++)r+=z.u[i]*z.u[j]*(ox[t][i][j]+oy[t][i][j]/B);
          r*=cost/(3*k);
          a=max(1e-11,a*(1.+gain*(r-1)));
       }
    }
    return false;
 }
