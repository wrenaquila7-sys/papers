// Bipartite graph of anchor vertices and their neighbours in each spherical link.
// Prescribed rotations at the anchors. A shared polygon side forces a face
// of length four in the bipartite graph, fixing corners at both ends.
struct Rotation {
 int vertices=0,r=0,goal;
 int left[20][5],right[5][20],have[20]={};
 int req[20][5]={},rim[20][20]={},ord[20];
 bool finish(){
    int seen[5]={},f=0;
    for(int i=0;i<vertices;i++){
       for(int mask=have[i];mask;mask&=mask-1){
          int h=__builtin_ctz(mask);
          if(seen[h]>>i&1)continue;
          f++;
          int g=h,j=i;
          do{
             seen[g]|=1<<j;
             j=right[g][j];g=left[j][g];
          }while(g!=h||j!=i);
       }
    }
    return f==goal;
 }
 bool rec(int p){
    if(p==vertices)return finish();
    int i=ord[p],a[5],d=0;
    for(int mask=have[i];mask;mask&=mask-1)a[d++]=__builtin_ctz(mask);
    assert(d>0);
    do{
       bool ok=true;
       for(int j=0;j<d;j++){
          int t=j+1==d?0:j+1,h=a[j],k=a[t];
          if(req[i][h]&&req[i][h]!=k+1){ok=false;break;}
          left[i][h]=k;
       }
       if(ok&&rec(p+1))return true;
    }while(next_permutation(a+1,a+d));
    return false;
 }
 bool check(const int*L,int side,const Cycle **c,const int*sign){
    int d[5]={0,1,2,3,4},e=0;
    for(int h=0;h<big;h++){
       auto &cy=*c[h];
       e+=cy.n;
       for(int i=0;i<cy.n;i++){
          int j=(i+1)%cy.n;
          int x=sign[h]?i:j,y=sign[h]?j:i;
          int v=L[cy.site[x]]+(side?cy.w[x]:cy.v[x]);
          int w=L[cy.site[y]]+(side?cy.w[y]:cy.v[y]);
          vertices=max(vertices,v+1);
          have[v]|=1<<h;
          right[h][v]=w;
          assert(!rim[v][w]);
          rim[v][w]=h+1;
          if(rim[w][v]){
              int g=rim[w][v]-1;
              req[w][h]=g+1;
              req[v][g]=h+1;
          }else r++;
       }
    }
    if(e+r>3*(big+vertices)-6)return false;
    int n=big;
    for(int i=0;i<vertices;i++){
       int u=d[__builtin_ctz(have[i])];
       for(int mask=have[i];mask;mask&=mask-1){
          int v=d[__builtin_ctz(mask)];
          if(u!=v){
             n--;for(int &k:d)if(k==v)k=u;
          }
       }
       ord[i]=i;
    }
    sort(ord,ord+vertices,[&](int i,int j){return popcount(unsigned(have[i]))<popcount(unsigned(have[j]));});
    goal=e-(big+vertices)+2*n;
    return rec(0);
 }
};
bool rotations(){
   Rotation A,B;
   return A.check(L0,0,selected,orientation)&&B.check(L1,1,selected,orientation);
}
