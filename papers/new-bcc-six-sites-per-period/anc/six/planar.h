 // Necessary spherical link conditions at both ends of the block.
 int L0[4]={},L1[4]={};
 bool planar(){
    int m=0,r=0,s=0;
    for(int i=0;i<4;i++){
      L0[i]=r;L1[i]=s;
      r+=q[i]->v.n;s+=q[i]->w.n;
      m+=q[i]->n;
    }
    if(m>2*(big+min(r,s))-4)return false;
    for(int h=0;h<2;h++){
      int inc[20]={};
      for(int i=0;i<4;i++)for(int j=0;j<q[i]->n;j++){
         int l=q[i]->edge[j];
         int k=h?L1[i]+l%8:L0[i]+l/8%8;
         inc[k]|=1<<(l/64);
      }
      // K_3,3 subgraphs, and the same bipartite Euler bound on all restrictions.
      for(int b=7;b<1<<big;b++){
         if(popcount(unsigned(b))<3)continue;
         int tot=0;
         for(int i=0;i<(h?s:r);i++)tot+=max(0,popcount(unsigned(inc[i]&b))-2);
         if(tot>2*popcount(unsigned(b))-4)return false;
      }
    }
    return true;
 }
 int rim[2][20][20]={};
 // Each rim edge on the link sphere is incident to at most two faces.
 // If two, their orientations in the oriented link sphere are opposite.
 int orientation[5]={};
#ifdef ROTATE
#include "rotation.h"
#endif
 bool orient(int n){
    if(n==big){
#ifdef ROTATE
       return rotations();
#else
       return true;
#endif
    }
    int h=order[n];
    auto &a=*selected[n];
    for(int r=0;r<1+!!n;r++){
       orientation[n]=r;int k=0;
       for(int i=0;i<a.n;i++){
          int j=(i+1)%a.n;
          int X=r?i:j,Y=r?j:i;
          int v=L0[a.site[X]]+a.v[X],w=L0[a.site[Y]]+a.v[Y],
              x=L1[a.site[X]]+a.w[X],y=L1[a.site[Y]]+a.w[Y];
          if(rim[0][v][w]||rim[1][x][y])break;
          rim[0][v][w]=rim[1][x][y]=1;
          k++;
       }
       bool good=(k==a.n&&orient(n+1));
       for(int i=0;i<k;i++){
          int j=(i+1)%a.n;
          int X=r?i:j,Y=r?j:i;
          int v=L0[a.site[X]]+a.v[X],w=L0[a.site[Y]]+a.v[Y],
              x=L1[a.site[X]]+a.w[X],y=L1[a.site[Y]]+a.w[Y];
          rim[0][v][w]=rim[1][x][y]=0;
       }
       if(good)return true;
    }
    return false;
 }
