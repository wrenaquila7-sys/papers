#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Assertions necessary
#endif
#include "fit.h"
using U=unsigned long long;
int n;
U rim,available;
U edgebit(int i,int j){return 1ULL<<(min(i,j)*8+max(i,j));}
bool can(int i,int j){
   if(j==i+1)return true;
   if(!(edgebit(i%n,j%n)&available))return false;
   for(int h=i+1;h<j;h++)if(can(i,h)&&can(h,j))return true;
   return false;
}
bool check(bool tri=false){
   Fit p(n-1,n);
   for(int i=1;i<n-1;i++)p.wedge(i,i+1,1);
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(available&edgebit(i,j)){
      p.basic(edge(i,j),rim&edgebit(i,j));
      if(tri)for(int k=0;k<i;k++)if((available&edgebit(k,i))&&(available&edgebit(k,j)))
         p.triple(edge(i,j),edge(k,i),edge(k,j));
   }
   return p.solve();
}
void run(int b){
   n=b;rim=0;
   for(int i=0;i<n;i++)rim|=edgebit(i,(i+1)%n);
   vector<U> diagonals;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!(rim&edgebit(i,j)))diagonals.push_back(edgebit(i,j));
   int total=0,unresolved=0;
   for(int x=0;x<(1<<diagonals.size());x++){
      available=rim;for(int y=x;y;y&=y-1)available|=diagonals[countr_zero(unsigned(y))];
      if(n==7){
         if(popcount(unsigned(x))!=4||!can(0,n-1))continue;
      }else{
         int must=(1<<n)-1;
         for(int r=1;r<(1<<n);r++)if(popcount(unsigned(r))>=3){
            int a=countr_zero(unsigned(r)),prev=a;
            bool ok=true;
            for(int i=a+1;i<=a+n;i++)if(r>>(i%n)&1){
               if(!can(prev,i)){ok=false;break;}
               prev=i;
            }
            if(ok)must&=r;
         }
         if(popcount(unsigned(must))>1)continue;
      }
      total++;
      if(!check(n==7)){
         assert(n==6&&popcount(unsigned(x))==3&&can(0,5));
         unresolved++;
         cout<<n<<" "<<x;
         for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if((available&~rim)&edgebit(i,j))cout<<" "<<i<<j;
         cout<<endl;
      }
   }
   cout<<"count "<<n<<" "<<total<<" "<<unresolved<<" "<<most<<endl;
}
int main(){run(6);}
