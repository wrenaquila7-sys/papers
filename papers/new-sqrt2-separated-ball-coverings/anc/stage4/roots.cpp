// Recount both conventions on the 39 legacy inputs.
#include <bits/stdc++.h>
#include "links.h"
using namespace std;
using namespace mix;
int main(int argc,char**argv){
  assert(argc==6);
  int a=stoi(argv[1]),b=stoi(argv[2]),n=stoi(argv[3]),h=stoi(argv[4]),q=stoi(argv[5]);
#if SHIFTED
  baseN=n;baseQ=q;
#else
  assert(q==0);
#endif
  startup();
  Mesh m(n,h,{rat(a,1000000),rup(b,1000000)});
  long long raw=0,kept=0,rawlinks=0,links_kept=0;
  for(int x=-h;x<h;x++)for(int y=-h;y<h;y++){
    if(x+y<-1)continue;
    for(int i=0;i<n/2;i++)if(m.possible({i,x}))
    for(int j=i;j<n/2;j++)if(m.possible({j,y})){
       bool tie=i==j?x>y:x+y==-1&&x<0;
       for(int t=i+j+1;t>=max(0,j-i-2-q/4);t--){
          Wedge w;
          if(!m.step(Cell({i,x},{j,y},i+j+1-t,131071),w))continue;
          int mult=17;
#if DEG==6
          if(w.flat)mult=1;
#endif
          raw++; rawlinks+=mult;
          if(!tie){kept++;links_kept+=mult;}
       }
    }
  }
  printf("%d.%d %lld %lld %lld %lld\n",DEG,a,raw,rawlinks,kept,links_kept);
}
