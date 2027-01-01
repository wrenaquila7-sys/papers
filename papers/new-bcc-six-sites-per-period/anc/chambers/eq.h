#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error assertions required
#endif
using M=uint64_t;
using I=__int128_t;
int lo(M v){return countr_zero(v);}
int pc(M v){return popcount(v);}
M bit(int i){assert(i>=0&&i<64);return M(1)<<i;}
#define FOR(a,m) for(M a=(m);a;a&=a-1)
struct Edge{
    int a,b,x,y;
    auto operator<=>(const Edge&)const=default;
    Edge rev()const{return {b,a,-x,-y};}
    Edge norm()const{return a<b?*this:rev();}
    Edge from(int v)const{assert(a==v||b==v);return v==a?*this:rev();}
    operator string()const{return to_string(a)+to_string(b)+"/"+to_string(x)+"/"+to_string(y);}
};
struct Graph{
    Edge ep[220];
    int z[220][7]={};
    int size=0;
    int get(Edge e){
       e=e.norm();
       for(int i=0;i<size;i++)if(ep[i]==e)return i;
       return -1;
    }
    int add(Edge e){
       e=e.norm();
       int i=get(e);if(i>=0)return i;
       assert(size<220&&e.a<e.b&&e.b<6);
       i=size++;
       ep[i]=e;
       fill_n(z[i],7,0);
       if(e.a)z[i][e.a-1]=-1;z[i][e.b-1]=1;
       z[i][5]=e.x;z[i][6]=e.y;
       return i;
    }
    M tri[12];int id=0;
    bool read(istream& in=cin){
       size=0;
       for(int j=0;j<12;j++){
          int a[3],x[3],y[3];
          for(int i=0;i<3;i++)if(!(in>>a[i]>>x[i]>>y[i])){assert(!i&&!j);return false;}
          M t=0;
          for(int i=0;i<3;i++)t|=bit(add({a[i],a[(i+1)%3],x[i],y[i]}));
          tri[j]=t;
       }
       assert(size==18);id++;return true;
    }
};
struct Dual:Graph{
    I mul(I a,I b){I v;if(__builtin_mul_overflow(a,b,&v))throw 1;return v;}
    I addi(I a,I b){I v;if(__builtin_add_overflow(a,b,&v))throw 1;return v;}
    long long tries=0,calls=0,iter=0;
    bool exact(int *w,int c){
       tries++;
       long long g[7][7]={};
       for(int i=0;i<size;i++)if(w[i]){
          assert(w[i]>0&&w[i]<=1000000);
          for(int j=0;j<7;j++)if(z[i][j])for(int k=0;k<7;k++)
            g[j][k]+=1LL*w[i]*z[i][j]*z[i][k];
       }
       I D[128];D[0]=1;
       try{
          for(int m=1;m<128;m++){
             int f=pc(m)-1;
             I d=0;int sign=f&1?-1:1;
             for(int r=m;r;r&=r-1,sign=-sign){
                 int k=lo(r);
                 if(g[f][k])d=addi(d,mul(D[m^(1<<k)],sign*g[f][k]));
             }
             D[m]=d;
          }
          return D[31]>0&&D[127]>0&&mul(36*1024,D[127])>mul(mul(125LL*c,c),D[31]);
       }catch(int){return false;}
    }
    double best=0;
    bool test(M mask,int more=-1,int rounds=30){
       calls++;best=1e6;
       int k[100],n=0;
       FOR(p,mask)k[n++]=lo(p);
       if(more>=0)k[n++]=more;
       double a[12],b[220];
       fill_n(a,12,tri[0]?0.5:0.0);
       for(int i=0;i<n;i++)b[k[i]]=1;
       if(more>=0)b[more]=3;
       for(int it=0;it<rounds;it++){
          iter++;
          double w[220]={},g[7][7]={},y[7][7]={},c=0;
          for(int i=0;i<12;i++){
             c+=9*a[i];
             FOR(t,tri[i])w[lo(t)]+=a[i];
          }
          for(int j=0;j<n;j++){
             int i=k[j];w[i]+=b[i];c+=4*b[i];
             for(int l=0;l<7;l++)if(z[i][l])for(int m=0;m<=l;m++)g[l][m]+=w[i]*z[i][l]*z[i][m];
          }
          double det=1;
          for(int l=0;l<7;l++){
             if(g[l][l]<=1e-14)return false;
             y[l][l]=1;
             if(l>=5)det*=g[l][l];
             for(int h=l+1;h<7;h++){
                double f=g[h][l]/g[l][l];
                for(int m=h;m<7;m++)g[m][h]-=f*g[m][l];
                for(int m=0;m<=l;m++)y[h][m]-=f*y[l][m];
             }
          }
          double val=c/sqrt(det);best=min(best,val);
          if(val<17.173){
             for(int scale:{16,128,1024,4096}){
                int wt[220]={},C=0;
                auto quant=[&](double x){return int(clamp(round(x*scale*16/c),0.,4096.));};
                for(int i=0;i<12;i++){
                   int v=quant(a[i]);C+=9*v;
                   FOR(t,tri[i])wt[lo(t)]+=v;
                }
                for(int j=0;j<n;j++){
                   int i=k[j],v=quant(b[i]);C+=4*v;wt[i]+=v;
                }
                if(exact(wt,C))return true;
             }
             return false;
          }
          double f[220],peak=0;
          for(int j=0;j<n;j++){
             int i=k[j];double s=0;
             for(int l=5;l<7;l++){
                double d=0;for(int m=0;m<=l;m++)d+=y[l][m]*z[i][m];
                s+=d*d/g[l][l];
             }
             f[i]=s*c/2;
             double p=f[i]/4;
             peak=max(peak,p);b[i]*=max(.01,p);
          }
          for(int i=0;i<12;i++){
             double p=0;FOR(t,tri[i])p+=f[lo(t)];
             p/=9;peak=max(peak,p);a[i]*=max(.01,p);
          }
          if(val>17.174*peak)return false;
       }
       return false;
    }
};
constexpr M base=(1ULL<<18)-1;
struct Base:Dual{
    bool build(){
       if(test(base,-1,80))return false;
       set<Edge> bad;
       for(int i=1;i<size;i++)for(int j=0;j<i;j++){
           auto p=ep[i],q=ep[j];
           for(int r:{p.a,p.b})if(r==q.a||r==q.b){
              auto a=p.from(r),b=q.from(r);
              if(a.b==b.b)continue;
              Edge e=Edge{a.b,b.b,b.x-a.x,b.y-a.y}.norm();
              if(get(e)>=0||bad.contains(e))continue;
              if(abs(e.x)>16||abs(e.y)>16){cerr<<"over "<<id<<endl;abort();}
              int v=add(e);
              if(test(base,v,55)){bad.insert(e);size--;}
           }
       }
       return true;
    }
};
