#include "rates.cpp"
using Mask=uint64_t;
using Masks=vector<Mask>;
#define B(i) (Mask(1)<<(i))
#define FOREACH(i,v) for(Mask _##i=(v),i;_##i&&((i=_##i&(-_##i)),true);_##i-=i)
int ind(Mask u){return __builtin_ctzll(u);}
struct Sym{
  V o,ex,ey,ez;
  V lin(V d) const{return x(d)*ex+y(d)*ey+z(d)*ez;}
  Shape app(Shape t)const{for(int&u:t)u=lin(u);sort(t.begin(),t.end());return t;}
};
vector<Sym> syms;
void symgen(){
  for(int o:U)for(int i:U)for(int j:U)for(int k:U){
     Sym s={o,i-o,j-o,k-o};
     if(abs(det(s.ex,s.ey,s.ez))==1&&s.app(U)+o==U)syms.push_back(s);
  }
  cout<<"automorphisms "<<syms.size()<<endl;
}
bool canon(const Match&m){
   for(auto s:syms){
      auto v=s.app(m.v),w=s.app(m.w);
      int r=v[0];v=v-r;w=w-r-s.o;
      if(v<m.v||(v==m.v&&w<m.w))return false;
   }
   return true;
}
bool parallel(const Shape&a,const Shape&b){
  auto n=cross(a[1]-a[0],a[2]-a[0]);
  for(int v:b)if(dot(n,v-b[0]))return false;
  return true;
}
long long stats[30];
struct Tet{int faces[4];int miss; Mask edges;};
using Tets=vector<Tet>;
struct Check{
   const Pattern &p;
   Shape G[10];
   int offset[10]={},cap[10],count[5],degree[60];
   int n;
   Tets tet;
   int ntri=0,occ[512];
   Mask masks[512];
   bool planes(){
      for(int i=0;i<10;i++)if(!full(p.t[i])){
         auto [a,b]=pairs[i];
         for(int j=0;j<i;j++)if(!full(p.t[j])){
            auto [u,v]=pairs[j];
            if(a!=u&&a!=v&&b!=u&&b!=v&&!parallel(G[i],G[j]))return false;
         }
      }
      return true;
   }
   int checktri[64][64];
   int lookup(int a,int b,int d){
      int t=pairidx[a][b];
      for(int i=0;i<G[t].n;i++)if(G[t][i]==d)return offset[t]+i;
      return -1;
   }
   bool support(){
      n=ntri=0;
      for(int i=0;i<10;i++){offset[i]=n;n+=G[i].n;}
      for(int a=0;a<3;a++)for(int b=a+1;b<4;b++)for(int c=b+1;c<5;c++){
         int t=ntri;
         int i=pairidx[a][b],j=pairidx[a][c];
         for(int x=0;x<G[i].n;x++)for(int y=0;y<G[j].n;y++){
             int z=lookup(b,c,G[j][y]-G[i][x]);
             int l=offset[i]+x,h=offset[j]+y;
             if(z<0){checktri[l][h]=-1;continue;}
             assert(ntri<512);masks[ntri]=B(l)|B(h)|B(z);
             checktri[l][h]=ntri++; 
         }
         if(ntri-t<p.q(a,b,c))return false;
      }
      stats[11]++;
      fill(occ,occ+ntri,0);
      for(int i=0;i<5;i++){
         int q[4];
         for(int k=0;k<4;k++)q[k]=k+(k>=i);
         auto [a,b,c,d]=q;
         int h=pairidx[a][b],j=pairidx[a][c],k=pairidx[a][d];
         int t=tet.size();
         for(int x=offset[h];x<offset[h]+G[h].n;x++)for(int y=offset[j];y<offset[j]+G[j].n;y++){
             int u=checktri[x][y];if(u<0)continue;
             int xy=ind(masks[u]&~(B(x)|B(y)));
             for(int z=offset[k];z<offset[k]+G[k].n;z++){
                int v=checktri[x][z],w=checktri[y][z];
                if(v<0||w<0)continue;
                int xz=ind(masks[v]&~(B(x)|B(z)));
                int l=checktri[xy][xz];
                assert(l>=0);
                tet.push_back({{u,v,w,l},i,masks[u]|masks[v]|masks[w]});
                occ[u]++;occ[v]++;occ[w]++;occ[l]++;
             }
         }
         if(int(tet.size())-t<p.r(i))return false;
      }
      stats[12]++;
      int old=-1;
      while(old!=int(tet.size())){
         old=tet.size();
         fill(count,count+5,0);fill(degree,degree+n,0);
         int f=0;
         for(int i=0;i<old;i++){
            const auto &t=tet[i];
            auto [a,b,c,d]=t.faces;
            if(min({occ[a],occ[b],occ[c],occ[d]})<2){
               occ[a]--;occ[b]--;occ[c]--;occ[d]--;
            }else{
               count[t.miss]++;
               FOREACH(e,t.edges)degree[ind(e)]++;
               tet[f++]=t;
            }
         }
         tet.resize(f);
         for(int i=0;i<5;i++)if(count[i]<p.r(i))return false;
         for(int i=0;i<n;i++)if(degree[i]<3)return false;
      }
      return true;
   }
#include "finish.h"
   void run(){
      stats[8]++;
      if(!planes())return;
      stats[9]++;
      if(!support())return;
      stats[13]++;
      if(int(tet.size())==p.T())stats[14]++;
      solve(vector<int>(tet.size()),true);
   }
};
