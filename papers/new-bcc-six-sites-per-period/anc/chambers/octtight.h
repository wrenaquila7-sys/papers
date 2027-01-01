// Include within a subclass of Test, after declaring Edge edge[40].
// Each term has coefficients in units of 1/K.
// sum wt |x|^2 + w^2 sum v t^2 + w^2 sum u (1-t)^2 <= A - B w^2.
struct Price{
 int e,f,g,ce,cf,cg,ve,vf,ug,A,B;
 double lam;
};
struct Law{
 int e,f,g,y,z,c; // c <= t_e + y t_f + z t_g, with a possible permutation
 double u;
};
bool tight(int s,int iter,int div=8){
 static constexpr int K=512;
 assert(div==8);
 vector<Price> rows;
 auto newRow=[&](int i,int j,int k,int a,int b,int c,int x,int y,int u,int A,int B){
    rows.push_back({i,j,k,a,b,c,x,y,u,A,B,0});
 };
 for(int e=0;e<n;e++){
    newRow(e,e,e,K,0,0,0,0,K,4*K,0);
    if((um>>e)&1){
       for(int i=1;i<=7;i++){
          // k=i/8
          int A=2*K+i*64+(8*K+i-1)/i,B=K+8*K/i;
          newRow(e,e,e,K,0,0,K+i*64,0,0,A,B);
       }
    }
 }
 for(int q=0;q<s;q++){
    int e=lo(extra[q]),f=lo(extra[q]^(M(1)<<e)),g=lo(Q[q]^extra[q]);
    newRow(e,f,g,2*K,2*K,K,2*K,2*K,K,16*K,8*K);
    for(int i=2;i<=7;i++)for(int j=1;j<=7;j++){
       int A=(8*K+i-1)/i,B=8*K/i-K;
       newRow(e,f,g,8*j*(8-i),8*(8-j)*(8-i),i*j*(8-j),64*j,64*(8-j),0,A,B);
    }
 }
 vector<Law> laws;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
    for(int h:{-1,1})for(int l:{-1,1}){
       bool tri=true;
       for(int u=0;u<7;u++)if(row[i][u]+h*row[j][u]+l*row[k][u]){tri=false;break;}
       if(tri){
          laws.push_back({i,j,k,1,1,1,0});
          laws.push_back({i,j,k,-1,-1,-1,0});
          laws.push_back({j,k,i,-1,-1,-1,0});
          laws.push_back({k,i,j,-1,-1,-1,0});
       }
    }
 }
 auto prove=[&](double scale,bool checkcone){
     using L=long long;
     L aw[45]={},av[45]={},au[45]={},add[45]={},a=0,b=0;
     for(auto r:rows){
        L z=L(clamp(round(scale*r.lam),0.,100000.));
        a+=z*r.A;b+=z*r.B;
        aw[r.e]+=z*r.ce;aw[r.f]+=z*r.cf;aw[r.g]+=z*r.cg;
        av[r.e]+=z*r.ve;av[r.f]+=z*r.vf;au[r.g]+=z*r.ug;
     }
     for(auto r:laws){
        L z=L(clamp(round(scale*r.u),0.,1000000000.));
        b+=r.c*z;add[r.e]+=z;add[r.f]+=r.y*z;add[r.g]+=r.z*z;
     }
     int wt[45]={};
     for(int i=0;i<n;i++){
        L t=au[i]+av[i],l=2*au[i]+add[i];
        if(aw[i]>1000000*K)return false;
        wt[i]=int(aw[i]/K);
        if(l<=0)b+=au[i];
        else if(l>=2*t)b+=av[i]-add[i];
        else b+=au[i]-L((I(l)*l+4*t-1)/(4*t));
     }
     if(b<0||a>1000000*K||b>1000000*K)return false;
     int A=int((a+K-1)/K),B=int(b/K);
     if(exact(wt,A,B))return true;
     return false;
 };
 for(auto &r:rows)r.lam=1./(r.A*rows.size());
 double last=1e100;
 for(int t=0;t<iter;t++){
    double Wt[45]={},V[45]={},U[45]={},a=0,b=0;
    for(auto r:rows){
       double z=r.lam;
       a+=z*r.A;b+=z*r.B;
       Wt[r.e]+=z*r.ce;Wt[r.f]+=z*r.cf;Wt[r.g]+=z*r.cg;
       V[r.e]+=z*r.ve;V[r.f]+=z*r.vf;U[r.g]+=z*r.ug;
    }
    double H[45],rhs[45],T[45],A2=a;
    for(int i=0;i<n;i++)rhs[i]=2*U[i],H[i]=2*(U[i]+V[i])+a*1e-8;
    for(auto &r:laws){
       rhs[r.e]+=r.u;rhs[r.f]+=r.u*r.y;rhs[r.g]+=r.u*r.z;
    }
    for(int round=0;round<4;round++)for(auto &r:laws){
       int i=r.e,j=r.f,k=r.g;
       double dif=r.c-rhs[i]/H[i]-rhs[j]/H[j]*r.y-rhs[k]/H[k]*r.z;
       double dz=max(-r.u,dif/(1/H[i]+1/H[j]+1/H[k]));
       r.u+=dz;rhs[i]+=dz;rhs[j]+=dz*r.y;rhs[k]+=dz*r.z;
    }
    for(auto &r:laws)b+=r.c*r.u;
    for(int i=0;i<n;i++){
       T[i]=clamp(rhs[i]/H[i],0.,1.);
       b+=U[i]+T[i]*(T[i]*(U[i]+V[i])-rhs[i]);
    }
    double R[7][7]={},L[7][7]={};
    for(int k=0;k<n;k++)for(int i=0;i<7;i++)if(row[k][i])for(int j=0;j<=i;j++)R[i][j]+=Wt[k]*row[k][i]*row[k][j];
    double det=1;
    for(int k=0;k<7;k++){
       if(!(R[k][k]>1e-15))return false;
       L[k][k]=1;if(k>=5)det*=R[k][k];
       for(int h=k+1;h<7;h++){
          double f=R[h][k]/R[k][k];
          for(int l=h;l<7;l++)R[l][h]-=f*R[l][k];
          for(int l=0;l<=k;l++)L[h][l]-=f*L[k][l];
       }
    }
    double w2=b<=0?1:min(1.,a/(3*b)),C=a-b*w2;
    double val=C*sqrt(w2/det);
    last=min(val,last);
    if(t==iter-1||t==63||t==179||val<17.15&&t%10==0){
        for(int v:{15000,38000,69000,117000}){
            if(prove(K*v/a,t==iter-1||t==179))return true;
        }
    }
    double f[45]={};
    for(int i=0;i<n;i++)for(int k=5;k<7;k++){
       double l=0;for(int j=0;j<=k;j++)l+=L[k][j]*row[i][j];
       f[i]+=l*l/R[k][k]*C/2;
    }
    for(auto &r:rows){
       int i=r.e,j=r.f,k=r.g;
       double loss=r.ve*T[i]*T[i]+r.vf*T[j]*T[j]+r.ug*(1-T[k])*(1-T[k]);
       double p=r.ce*f[i]+r.cf*f[j]+r.cg*f[k]+(r.B+loss)*w2;
       r.lam*=max(0.05,p/r.A);
    }
 }
 best=last;
 return false;
}

