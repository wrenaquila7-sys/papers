struct Extended:Graph{
 Extended(const Graph &g):Graph(g){}
 // A real vector of coefficients at the vertices of each inscribed tetrahedron.
 // The normalized Gram matrix of vertices on their common sphere gives
 // sum_{i<j} y_i y_j l_ij^2 <= (sum y_i)^2, with either sign permitted.
 bool extra(int rounds=200){
    struct Block{
       int e[6],size;
       double q[4],grad[4],v[4],orig[4];
    };
    Block t[80]={};
    int n=0;
    for(auto r:test){
       assert(n<75);
       assert(r.count==1||r.count==3||r.count==6);
       int count=t[n].size=r.count==1?2:r.count==3?3:4;
       for(int i=0;i<r.count;i++)t[n].e[i]=labels[r.start+i];
       for(int i=0;i<count;i++)t[n].q[i]=1./count,t[n].v[i]=0;
       n++;
    }
    if(!n)return false;
    assert(n<=75);
    double lam[80]={},old[80]={},momentum[80]={};
    auto verify=[&](int scale){
       Matrix A{d};
       int w[80]={};
       for(int j=0;j<n;j++){
          int z[4],u=0,r=0;
          for(int i=0;i<t[j].size;i++){
             double f=scale*t[j].q[i];
             if(!(abs(f)<100))return false;
             z[i]=round(f);u+=z[i];
          }
          A.cost+=u*u;
          for(int i=0;i<t[j].size;i++)for(int k=i+1;k<t[j].size;k++)w[t[j].e[r++]]+=z[i]*z[k];
       }
       for(int j=0;j<m;j++){
          if(!(lam[j]>=0&&lam[j]<=16))return false;
          int u=round(lam[j]*scale*scale/25);
          A.cost-=4*u;
          w[j]-=25*u;
       }
       if(A.cost<=0)return false;
       for(int j=0;j<m;j++)A.put(a[ep[j]],b[ep[j]],v[j],w[j]);
       try{return A.check();}catch(int){return false;}
    };
    double step=.10,mu=.68,last=-1;
    for(int it=0;it<rounds;it++){
       double w[80]={},K[80],h[6][6]={},C=0;
       Pt L[80],R[6]={};
       for(int j=0;j<n;j++){
          auto &s=t[j];double z=s.q[0]+s.q[1]+s.q[2]+s.q[3]; C+=z*z;
          int u=0;
          for(int k=0;k<t[j].size;k++)for(int l=k+1;l<t[j].size;l++)w[s.e[u++]]+=s.q[k]*s.q[l];
       }
       for(int j=0;j<m;j++)C-=.16*lam[j],w[j]-=lam[j];
       for(int i=0;i<l;i++){
          int x=a[i],y=b[i]; Pt r{}; double f=0;
          for(int j=offset[i];j<offset[i]+edge[i].n;j++){
             r=r+P[j]*w[j];f+=w[j];
          }
          h[x][x]+=f;h[y][y]+=f;h[x][y]-=f;h[y][x]-=f;
          R[x]=R[x]-r;R[y]=R[y]+r;
       }
       bool ok=true;
       for(int i=1;i<=d;i++){
          if(!(h[i][i]>1e-20)){ok=false;break;}
          double r=1./h[i][i];R[i]=R[i]*r;
          for(int j=i+1;j<=d;j++)h[i][j]*=r;
          for(int j=1;j<=d;j++)if(j!=i){
             double f=h[j][i];R[j]=R[j]-R[i]*f;
             for(int k=i+1;k<=d;k++)h[j][k]-=f*h[i][k];
          }
       }
       R[0]={};
       Gram G;
       for(int j=0;j<m;j++){
          int u=ep[j];L[j]=P[j]-(R[b[u]]-R[a[u]]);G.add(L[j],w[j]);
       }
       Gram J=G.adj();double det=G.det(J);
       double val=27*W2*det/(C*C*C);
       if(!ok||G.aa<=0||J.cc<=0||!(val>0)||val<last*(1-1e-4)){
          if(it==0)return false;
          for(int j=0;j<n;j++)for(int k=0;k<t[j].size;k++)t[j].q[k]=t[j].orig[k],t[j].v[k]=0;
          for(int j=0;j<m;j++)lam[j]=old[j],momentum[j]=0;
          step*=.48;
          continue;
       }
       if(val>1.001&&verify(20))return true;
       if(val>1.00002&&verify(32))return true;
       if(val>1.00002&&it%8==0&&verify(60))return true;
       for(int j=0;j<m;j++)K[j]=J.quad(L[j])*C/(3*det);
       for(int j=0;j<n;j++){
          auto &s=t[j];
          double z=s.q[0]+s.q[1]+s.q[2]+s.q[3];
          for(int i=0;i<t[j].size;i++)s.grad[i]=-2*z;
          int u=0;
          for(int k=0;k<t[j].size;k++)for(int l=k+1;l<t[j].size;l++){
             double f=K[s.e[u++]];
             s.grad[k]+=s.q[l]*f;s.grad[l]+=s.q[k]*f;
          }
          for(int i=0;i<t[j].size;i++){
             s.orig[i]=s.q[i];
             s.v[i]=s.v[i]*mu+step*s.grad[i];
             s.q[i]+=s.v[i];
          }
       }
       for(int j=0;j<m;j++){
          old[j]=lam[j];
          momentum[j]=min(2.,max(-lam[j],momentum[j]*mu+step*(.16-K[j])));
          lam[j]+=momentum[j];
       }
       last=val;step=min(.22,step*1.06);
    }
    return false;
 }
};
