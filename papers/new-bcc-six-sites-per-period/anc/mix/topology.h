// For a projection onto a plane of lattice area > 16/sqrt5,
// use tests on the three blocks in a colour triple.
using P2=pair<int,int>;
P2 dif(int i,int j){return {dx[i]-dx[j],dy[i]-dy[j]};}
int cross(P2 p,P2 q){return p.first*q.second-p.second*q.first;}
int normal(P2 v){
  auto [x,y]=v;if(x<0||(!x&&y<0))x=-x,y=-y;
  return x*32+y+9;
}
int dir[10][16];
int complement[3][10];
int forced[1050];
void make_topology(){
   for(int i=0;i<10;i++){
      for(int j=0;j<16;j++){
         dir[i][j]=-1;
         if(pop(j)==2)dir[i][j]=normal(dif(4*i+idx(j),4*i+idx(j&(j-1))));
         if(pop(j)>2)dir[i][j]=0;
      }
   }
}
struct Restrict{
   M allow=0;
   int requirement=0,opp=-1;
   bool load(M E,int i,int j,int k){
      int h[]={i/4,j/4,k/4};
      int cc=0,base[3]={},n=0;
      P2 v[11];int nv=0;int X=0,Y=0;
      for(int g:h){
         cc|=1<<a[g*4]|1<<b[g*4];
         if(M z=E&block[g]){
            int l=idx(z);
            base[n++]=l;
            FOR(f,z&(z-1))v[nv++]=dif(idx(f),l);
         }
      }
      if(n<2||pop(E)<3)return false;
      if(n==3){
         sort(base,base+3);
         v[nv++]={dx[base[0]]-dx[base[1]]+dx[base[2]],dy[base[0]]-dy[base[1]]+dy[base[2]]};
      }
      int det=0;
      for(int i=0;i<nv;i++)for(int j=0;j<i;j++)det=gcd(det,abs(cross(v[i],v[j])));
      // Either the complement has at most one wall (then both projected periods occur),
      // or there are two walls (then the walks generate their primitive direction).
      if(det>1)return false;
      if(!det){
         int p=-1;
         for(int t=0;t<nv;t++)if(v[t]!=P2{}){
            if(!p||p==-1)p=normal(v[t]);
         }
         if(p==-1)return false;
         int l=(31^cc);opp=pnum[idx(l)][idx(l&(l-1))];
         requirement=p;
      }
      M cand=0;
      FOR(f,E)if(!dual(E,f,0))cand|=f;
      allow=(all&~(block[h[0]]|block[h[1]]|block[h[2]]))|cand;
      return true;
   }
};
