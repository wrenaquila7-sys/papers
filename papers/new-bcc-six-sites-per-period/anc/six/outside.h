// Include sites outside the chosen tetrahedron with nonpositive coefficients.
// Its empty circumsphere implies the cost inequality if total weight is positive.
struct Outer {
 struct Point{ int c; V v; };
 struct Var {
    double x=0,p=0,w=0;
    void step(double rate,double grad,int sign){
       p=x;w=.72*w+rate*grad;x+=w;
       if((sign<0&&x>0)||(sign>0&&x<0))x=w=0;
    }
    void undo(){x=p;w=0;}
 };
 struct Block {
    int n=0;
    Point a[60];Var y[60];
    void add(int i,int v){
       for(int j=0;j<n;j++)if(i==a[j].c&&v==a[j].v)return;
       assert(n<60);
       if(n<4)y[n].x=.25;
       a[n++]={i,v};
    }
 };
 Block T[40];
 Var mu[80];
 struct Mat{
    double g[8][8]={},C=0;
    void add(int i,int j,V v,int d,double w){
       if(!w)return;
       int u[8]={};
       if(i)u[i-1]--;if(j)u[j-1]++;
       u[d]=x(v);u[d+1]=y(v);u[d+2]=::z(v);
       for(int a=0;a<d+3;a++)if(u[a])for(int b=0;b<d+3;b++)if(u[b])
          g[a][b]+=u[a]*u[b]*w;
    }
    Pt L[6]={};
    Gram J;
    double f=0;
    double eval(int d){
       if(!(C>0))return -1;
       for(int i=0;i<d;i++){
          if(!(g[i][i]>1e-13))return -1;
          double r=1/g[i][i];
          for(int j=i+1;j<d+3;j++)g[i][j]*=r;
          for(int j=0;j<d+3;j++)if(j!=i){
              double u=g[j][i];
              for(int k=i+1;k<d+3;k++)g[j][k]-=u*g[i][k];
          }
       }
       for(int i=0;i<d;i++)L[i+1]={g[i][d],g[i][d+1],g[i][d+2]};
       Gram G{g[d][d],g[d+1][d+1],g[d+2][d+2],g[d][d+1],g[d+1][d+2],g[d][d+2]};
       J=G.adj();double det=G.det(J);
       if(!(G.aa>0&&J.cc>0&&det>0))return -1;
       f=C/(3*det);
       return 27*W2*det/(C*C*C);
    }
    double size(Pt v){return f*J.quad(v);}
 };
 bool solve(const Cycles&o,const Graph&g,int rounds=90){
    int n=o.nt;
    for(int j=0;j<n;j++){
       auto [u,i,k,v,w,a,b,e]=o.t[j];
       auto&s=T[j];
       s.add(0,0);s.add(1,U[u]);s.add(i+2,o.q[i]->v[v]);s.add(k+2,o.q[k]->v[a]);
       assert(s.n==4);
       for(V p:U){s.add(1,p);s.add(0,U[u]-p);}
       for(int l=0;l<4;l++){
          for(V p:o.q[l]->v)s.add(2+l,p);
          for(V p:o.q[l]->w)s.add(2+l,p+U[u]);
       }
    }
    auto verify=[&](int scale){
       Matrix A{g.d};
       for(int j=0;j<n;j++){
          auto &s=T[j];int u=0,z[60];
          for(int i=0;i<s.n;i++){
             double f=s.y[i].x*scale;
             if(!(abs(f)<96))return false;
             z[i]=round(f);u+=z[i];
             if(i>=4&&z[i]>0)return false;
             if(!z[i])continue;
             for(int k=0;k<i;k++)if(z[k])
                A.put(s.a[k].c,s.a[i].c,s.a[i].v-s.a[k].v,z[k]*z[i]);
          }
          if(u<0)return false;
          A.cost+=u*u;
       }
       for(int i=0;i<g.m;i++){
          if(!(mu[i].x>=0&&mu[i].x<16))return false;
          int r=round(mu[i].x*scale*scale/25);
          int b=g.ep[i];A.cost-=4*r;
          A.put(g.a[b],g.b[b],g.v[i],-25*r);
       }
       if(A.cost<=0)return false;
       try{return A.check();}catch(int){return false;}
    };
    double last=-1,rate=.055;
    for(int it=0;it<rounds;it++){
       Mat M;bool ok=true;
       for(int j=0;j<n;j++){
          auto &s=T[j];double u=0;
          for(int i=0;i<s.n;i++){
             double y=s.y[i].x;
             if(!y)continue;
             u+=y;
             for(int k=0;k<i;k++)if(s.y[k].x)
                M.add(s.a[k].c,s.a[i].c,s.a[i].v-s.a[k].v,g.d,y*s.y[k].x);
          }
          M.C+=u*u;
          if(u<0)ok=false;
       }
       for(int i=0;i<g.m;i++){
          int b=g.ep[i];M.C-=.16*mu[i].x;
          M.add(g.a[b],g.b[b],g.v[i],g.d,-mu[i].x);
       }
       double val=M.eval(g.d);
       if(!ok||!(val>0)||val<last*(1-1e-5)){
          if(it==0)return false;
          rate*=.5;
          for(int j=0;j<n;j++)for(int k=0;k<T[j].n;k++)T[j].y[k].undo();
          for(int i=0;i<g.m;i++)mu[i].undo();
          continue;
       }
       if(val>1.002&&verify(20))return true;
       if(val>1.00001&&verify(32))return true;
       for(int j=0;j<n;j++){
          auto&s=T[j];
          Pt L[60],R{};
          double sum=0,z=0,K[60];
          for(int k=0;k<s.n;k++){
              L[k]=pt(s.a[k].v)-M.L[s.a[k].c];
              K[k]=M.size(L[k]);
              double w=s.y[k].x;
              R=R+L[k]*w;
              sum+=w;z+=w*K[k];
          }
          double q=M.size(R);
          // sum_t y_t |L_i - L_t|^2 - 2 sum_t y_t.
          for(int k=0;k<s.n;k++){
             double grad=(sum-1)*K[k]+z-2*sum+M.size(L[k]-R)-q;
             s.y[k].step(rate,grad,k<4?0:-1);
          }
       }
       for(int i=0;i<g.m;i++){
          int b=g.ep[i];
          double r=M.size(g.P[i]-(M.L[g.b[b]]-M.L[g.a[b]]));
          mu[i].step(rate,.16-r,1);
       }
       last=val;rate=min(.12,rate*1.1);
    }
    return false;
 }
};
