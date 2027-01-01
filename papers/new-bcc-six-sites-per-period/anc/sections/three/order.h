#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Needs asserts
#endif
using U=uint32_t;
using M=uint64_t;
int low(auto x){return countr_zero(x);}
constexpr int n=6;
struct Model{
   int A[36],B[36],dx[36],dy[36],row[36][7]={};
   M inc[6]={},pairEdge[6][6]={};
   vector<M> tri;
   M Q[24]={},bits[6][16]={},face[24]={};
   U byface[64]={},byedge[36]={};
   U adj[24]={};
   int diff[24][24]={};
   int offset(int i,int j,int w)const{
       int k=6*(i%6)+2*(j-i-1);
       int b=dx[k]-w;return b<0||b>1?-1:k+b;
   }
   void init(string code){
       assert(code.size()==12);
       for(int i=0;i<36;i++){
           int a=i/6,r=i/2%3+1,b=(a+r)%6;
           int s=r==1?0:code[6*(r-2)+a]-'0';
           A[i]=a;B[i]=b;dx[i]=-s-i%2;dy[i]=(a+r)/6;
           int x=min(a,b),y=max(a,b);
           inc[a]|=1ULL<<i;inc[b]|=1ULL<<i;
           pairEdge[x][y]|=1ULL<<i;
           if(a)row[i][a-1]--;if(b)row[i][b-1]++;
           row[i][5]=dx[i];row[i][6]=dy[i];
       }
       for(int i=0;i<6;i++){
          int t=0;
          for(int l=0;l<8;l++){
             int a[4]={};M e=0;bool good=true;
             for(int j=1;j<4;j++)a[j]=dx[6*i+2*(j-1)+((l>>(j-1))&1)];
             for(int j=1;j<4;j++)for(int h=0;h<j;h++){
                int k=offset(i+h,i+j,a[j]-a[h]);
                if(k<0)good=false;else e|=1ULL<<k;
             }
             if(!good)continue;
             assert(t<4&&popcount(e)==6);
             int v=4*i+t++;Q[v]=e;
             for(M p=e;p;p&=p-1)byedge[low(p)]|=1U<<v;
             for(int k=0;k<4;k++){
                 M f=e&~inc[(i+k)%6];assert(popcount(f)==3);
                 int a=find(tri.begin(),tri.end(),f)-tri.begin();
                 if(a==tri.size())tri.push_back(f);assert(a<64);
                 face[v]|=1ULL<<a;byface[a]|=1U<<v;
             }
          }
          assert(t==4);
          for(int m=1;m<=15;m++)bits[i][m]=bits[i][m&(m-1)]|Q[4*i+low(unsigned(m))];
       }
       assert(tri.size()==54);
       for(int i=0;i<24;i++)for(int j=0;j<i;j++)if(face[i]&face[j]){
          assert(popcount(face[i]&face[j])==1);
          adj[i]|=1U<<j;adj[j]|=1U<<i;
          int a=i/4,b=j/4,y=0,x=0;
          if(a!=b){
             if(a==b+1){
                 for(M v=Q[j]&pairEdge[b][a];v;v&=v-1)x=-dx[low(v)];
             }else{
                 assert(a==5&&b==0);y=1;
                 for(M v=Q[i]&pairEdge[0][5];v;v&=v-1)x=dx[low(v)];
             }
          }else{
             int u=low(tri[low(face[i]&face[j])]);int c=A[u];
             if(c!=a){
                M g=pairEdge[min(a,c)][max(a,c)];
                x=dx[low(Q[i]&g)]-dx[low(Q[j]&g)];
             }
          }
          diff[i][j]=x+128*y;diff[j][i]=-diff[i][j];
       }
   }
   bool rank2(U S){
      U seen=0,go=0;int d[24]={};
      while(S){
         if(popcount(S)<7)return false;
         seen=go=S&-S;
         int p=0;
         while(go){
            int i=low(go);go&=go-1;
            for(U r=adj[i]&S;r;r&=r-1){
               int j=low(r);int b=d[i]+diff[i][j];
               if(seen>>j&1){
                  int u=b-d[j];
                  if(u){
                     if(!p)p=u;
                     else{
                        auto x=[](int a){return ((a+64)&127)-64;};
                        if(x(u)*p!=x(p)*u)return true;
                     }
                  }
               }else{seen|=1<<j;go|=1<<j;d[j]=b;}
            }
         }
         S^=seen;
      }
      return false;
   }
};
