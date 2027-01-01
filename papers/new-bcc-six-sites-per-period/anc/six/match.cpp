#include "triple.cpp"
struct Test {
     int start,count,c;
};
struct Graph {
   Shape edge[16];
   int a[16],b[16];
   int n=0,m=0,l=0,d=0,idx[6][6]={},offset[16];
   int ep[80],v[80];
   Pt P[80];
   vector<Test> test;
   vector<int> labels;
   void add(int i,int j,const Shape& sh){
      assert(i<j);
      idx[i][j]=idx[j][i]=l;
      a[l]=i;b[l]=j;
      edge[l]=sh;
      d=max(d,j);
      offset[l]=m;
      for(int w:sh){
         ep[m]=l;v[m]=w;P[m]=pt(w);
         test.push_back({(int)labels.size(),1,4});labels.push_back(m++);
      }
      l++;
   }
   void face(int x,int y,int z){
      int st=labels.size();
      labels.insert(labels.end(),{x,y,z});
      test.push_back({st,3,9});
   }
   void tet(int x,int y,int z,int u,int v,int w){
      int st=labels.size();
      labels.insert(labels.end(),{x,y,z,u,v,w});
      test.push_back({st,6,16});
   }
#include "signed.h"
   void popface(){test.pop_back();labels.resize(labels.size()-3);}
   long long howmany=0;
   bool exact(double *w,double sum){
      Matrix A{d};
      int W[80]={};
      for(int i=0;i<(int)test.size();i++){
         auto [u,n,c]=test[i];
         int t=weight(8192*w[i]/(sum*c));
         A.cost+=c*t;
         assert(c>0&&n>0&&t>=0&&t<=8193);
         for(int j=0;j<n;j++){int &r=W[labels[u+j]];assert(r<99000000);r+=t;}
      }
      for(int i=0;i<m;i++)A.put(a[ep[i]],b[ep[i]],v[i],W[i]);
      return A.check();
   }
   void pack(int h,int need,int c){
      int n=test.size()-h;
      assert(n>=need && need>=0);
      if(n==need||!n)return;
      int start=test[h].start;
      test.resize(h);
      test.push_back({start,(int)labels.size()-start,c*need+4*((int)labels.size()-start)/n*(n-need)});
   }
   bool bad(int nit=24, double q0=1.0){
      double w[512],W[80],K[80],h[6][6];
      Pt L[80],R[6];
      int s=test.size();
      assert(s<512);
      d_calls++;
      for(int i=0;i<s;i++)w[i]=1./s;
      for(int it=0;it<nit;it++){
         steps++;
         memset(W,0,m*sizeof(double));
         double sum=0;
         for(int i=0;i<s;i++){
            auto [j,k,c]=test[i];
            double t=w[i]/c;sum+=w[i];
            for(int y=0;y<k;y++)W[labels[j+y]]+=t;
         }
         memset(h,0,sizeof(h));for(int i=0;i<=d;i++)R[i]={};
         for(int i=0;i<l;i++){
            int x=a[i],y=b[i]; Pt r{}; double t=0;
            for(int j=offset[i];j<offset[i]+edge[i].n;j++){
               r=r+P[j]*W[j];t+=W[j];
            }
            h[x][x]+=t;h[y][y]+=t;h[x][y]-=t;h[y][x]-=t;
            R[x]=R[x]-r;R[y]=R[y]+r;
         }
         for(int i=1;i<=d;i++){
            if(!(h[i][i]>1e-30))return false;
            double r=1./h[i][i];R[i]=R[i]*r;
            for(int j=i+1;j<=d;j++)h[i][j]*=r;
            for(int j=1;j<=d;j++)if(j!=i){
               double t=h[j][i];
               R[j]=R[j]-R[i]*t;
               for(int k=i+1;k<=d;k++)h[j][k]-=t*h[i][k];
            }
         }
         R[0]={};
         Gram G;
         for(int j=0;j<m;j++){
            int t=ep[j];
            L[j]=P[j]-(R[b[t]]-R[a[t]]);
            G.add(L[j],W[j]);
         }
         Gram J=G.adj();
         double det=G.det(J);
         if(27*W2*det>1.0000001*q0*sum*sum*sum)return exact(w,sum);
         if(det<1e-25)return false;
         for(int j=0;j<m;j++)K[j]=J.quad(L[j])*sum/(3*det);
         double f=0;
         for(int i=0;i<s;i++){
            auto [j,k,c]=test[i];
            double t=0;
            for(int y=0;y<k;y++)t+=K[labels[j+y]];
            double u=t/c;
            f=max(f,u);w[i]*=max(.03,u);
         }
         if(f*f*f*27*W2*det<q0*.999999*sum*sum*sum)return false;
      }
      return false;
   }
};
struct Match{
   Shape v,w;
   int a[36],b[36],c[36],q=0;
   Match(const Shape&A,const Shape&B):v(A),w(B){
      for(int i=0;i<U.n;i++)for(int j=0;j<v.n;j++)for(int k=0;k<w.n;k++)
        if(v[j]-w[k]==U[i])a[q]=i,b[q]=j,c[q++]=k;
   }
   Graph graph()const{
      Graph g;g.add(0,1,U);g.add(0,2,v);g.add(1,2,w);return g;
   }
   bool sub(Graph&g,int l,int n)const{
      if(!n)return !g.bad();
      for(int i=l;i+n<=q;i++){
         g.face(a[i],U.n+b[i],U.n+v.n+c[i]);
         bool t=sub(g,i+1,n-1);
         g.popface();
         if(t)return true;
      }
      return false;
   }
   int run()const{
      int t=U.n+v.n+w.n-1;
      auto g=graph();
      if(g.bad())return big+1;
      for(int d=max(0,t-q);d<=big;d++)if(sub(g,0,t-d))return d;
      return big+1;
   }
};
int size1(int i){return i==7?4:i==8?6:i;}
vector<Match> match[9][9][7];
void make(){
 for(int i=1;i<9;i++)for(int j=1;j<=i;j++){
    if(shapes[i].empty()||shapes[j].empty())continue;
    int t=big+size1(i)+size1(j)-1;
    for(auto v:shapes[i])for(auto w:shapes[j]){
       int l[216],n=0;
       for(int y:v)for(int x:w)for(int u:U)l[n++]=y-u-x;
       sort(l,l+n);
       for(int k=0;k<n;){int zz=k+1;while(zz<n&&l[zz]==l[k])zz++;
         if(zz-k>=t-big){
            auto WW=w+l[k];
            Match r(v,WW);
            int z=r.run();
            for(int d=z;d<=big;d++){
               match[i][j][d].push_back(r);
               if(i!=j)match[j][i][d].emplace_back(WW.neg().norm(),v.neg()+WW[WW.n-1]);
            }
         }
         k=zz;
       }
    }
    cout<<i<<j;
    for(int r=0;r<=big;r++)cout<<" "<<match[i][j][r].size();
    cout<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
}
