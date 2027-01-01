#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Assertions needed
#endif
using M=unsigned;
int wt(M x){return popcount(x);}
int dot(int x,int y){return wt(x&y)&1;}
int plane[8],orth[8][8],permuted[256][8];
struct Edge{
 int a=0,normals=0,s=0,m=0,q[4]={},n=0;
 void set(int v){
    m=v;n=0;
    for(int i=0;i<8;i++)if(v>>i&1){assert(n<4);q[n++]=i;}
    s=q[0];
    for(int i=1;i<8;i++)if(!(m&~permuted[plane[i]][s]))normals|=1<<i;
 }
};
Edge all[256],E[6][6];
vector<int> opts[5][2];
using U=uint64_t;
U adj[4][6][256][256],an[4][2][256];
int first;
int sym[24][2][256];
int torus[6]={},sh[8];
int face01[256][256];
int allowed[6][6];
unsigned char tr[256][256][256];
int T,n[6],size0[6][6],need[6][6][6][6],face[6][6][6],delta[64];
long long total,ok,stats[6][6];
void init(){
 for(int a=1;a<8;a++)for(int b=0;b<8;b++)if(!dot(a,b))plane[a]|=1<<b;
 for(int a=1;a<8;a++)for(int b=1;b<8;b++)if(a!=b)orth[a][b]=countr_zero(M(plane[a]&plane[b]&254));
 for(int x=0;x<256;x++)for(int v=0;v<8;v++)for(int i=0;i<8;i++)if(x>>i&1)
    permuted[x][v]|=1<<(i^v);
 first=23; // 0,1,2,4
 vector<int> masks;
 for(int m=1;m<256;m++)if(wt(m)<=3||m==first){
     all[m].set(m);
     opts[wt(m)][1].push_back(m);
     if((wt(m)==3&&!(all[m].q[0]^all[m].q[1]^all[m].q[2]))||(wt(m)<3&&(m&1))||m==first)opts[wt(m)][0].push_back(m);
     masks.push_back(m);
 }
 for(int a:masks)for(int b:masks)for(int c:masks){
    auto &x=all[a],&y=all[b],&z=all[c];
    int h=x.normals&y.normals&z.normals;
    int offset=x.s^y.s^z.s;
    bool bad=false;
    for(int l=h;l;l&=l-1)if(!dot(countr_zero(M(l)),offset))bad=true;
    if(bad)continue;
    int w=1;
    for(int j=0;j<x.n;j++)w+=wt(permuted[b][x.q[j]]&c);
    tr[a][b][c]=w;
 }
 for(int sz=1;sz<=3;sz++){
    int i=0;
    for(int m:opts[sz][1]){
       U b=U(1)<<i++;
       for(int h=0;h<256;h++)if((h&all[m].normals)==all[m].normals){
          an[sz][1][h]|=b;
          if(find(opts[sz][0].begin(),opts[sz][0].end(),m)!=opts[sz][0].end())
             an[sz][0][h]|=b;
       }
       for(int u:masks)for(int v:masks)
          for(int q=0;q<=5&&q<tr[u][v][m];q++)adj[sz][q][u][v]|=b;
    }
    assert(i<=64);
 }
 int g=0;
 int t[4]={0,1,2,4};
 do{
    int i=t[0]^t[1],j=t[0]^t[2],k=t[0]^t[3];
    for(int m:masks)for(int x=0;x<8;x++)if(m>>x&1){
        int y=(x&1?i:0)^(x&2?j:0)^(x&4?k:0);
        sym[g][0][m]|=1<<y;
        sym[g][1][m]|=1<<(y^t[0]);
    }
    assert(sym[g][1][first]==first);
    g++;
 }while(next_permutation(t,t+4));
 for(int u:masks)if(wt(u)==3&&(u&first)==u){
    assert(wt(all[u].normals)==1);
    int h=countr_zero(M(all[u].normals));
    sh[h]=1+(all[u].q[0]^all[u].q[1]^all[u].q[2]);
 }
 for(int u:masks)for(int v:masks)if(u!=first&&v!=first){
    int rows[3]={};
    for(int i=0;i<all[u].n;i++)rows[i]=permuted[first][all[u].q[i]]&v;
    int best=0;
    for(int x=rows[0];;x=(x-1)&rows[0]){
       for(int y=rows[1];;y=(y-1)&rows[1]){
          if(wt(x&y)<=1)for(int z=rows[2];;z=(z-1)&rows[2]){
             if(wt(y&z)<=1&&wt(x&z)<=1)best=max(best,wt(x)+wt(y)+wt(z));
             if(!z)break;
          }
          if(!y)break;
       }
       if(!x)break;
    }
    face01[u][v]=best;
 }
 assert(g==24);
}
void counts(const string &s){
   assert(s.size()==25);
   T=-6;int h=0;
   fill(n,n+6,0);
   for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
      int t=s[h++]-'0';size0[i][j]=size0[j][i]=t;
      n[i]+=t;n[j]+=t;T+=t;allowed[i][j]=254;
   }
   for(int i=1;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
       int m=(1<<i)+(1<<j)+(1<<k);delta[m]=delta[63-m]=s[h]=='x'?-1:s[h]-'0';h++;
   }
   for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
      int m=(1<<i)+(1<<j)+(1<<k);
      face[i][j][k]=size0[i][j]+size0[i][k]+size0[j][k]-5-delta[m];
      assert(face[i][j][k]>=0&&face[i][j][k]<=6);
      for(int l=k+1;l<6;l++){
         int y=63-m-(1<<l),a=countr_zero(M(y)),b=countr_zero(M(y&(y-1)));
         int r=T-12-n[a]-n[b]+2*size0[a][b];
         for(int t=0;t<6;t++)if(a!=t&&b!=t)r-=delta[y+(1<<t)];
         need[i][j][k][l]=r;assert(r>=0);
      }
   }
}
Edge& edge(int i,int j){return E[min(i,j)][max(i,j)];}
int limit_pair(int a,int b,int c,int d,int ok){
 auto &p=edge(a,b),&q=edge(c,d);
 int m=edge(a,c).m,n=edge(a,d).m;
 for(int y=q.normals;y;y&=y-1){
    int f=countr_zero(M(y));
    int t=plane[f],r=permuted[t][q.s];
    int active=0;
    for(int j=0;j<p.n;j++){
       int u=p.q[j];
       int v=m&permuted[edge(b,c).m][u],w=n&permuted[edge(b,d).m][u];
       if(((t&v)||(r&w))&&((~t&v)||(~r&w)))active|=1<<u;
    }
    for(int z=ok&~(1<<f);z;z&=z-1){
       int g=countr_zero(M(z)),D=orth[f][g];
       if(!(active&permuted[active][D])&&!(D==7&&active==first))ok^=1<<g;
    }
    if(!ok)return 0;
 }
 return ok;
}
bool quad(int a,int b,int c,int d,int f,int g){
 if(f==0&&g==1)return true;
 int &ok=allowed[f][g];
 for(int j=0;j<3;j++){
    ok=limit_pair(a,b,c,d,ok);if(!ok)return false;
    ok=limit_pair(c,d,a,b,ok);if(!ok)return false;
    int v=b;b=c;c=d;d=v;
 }
 if(g<d||(g==d&&f<c)){
    int h=E[f][g].normals;
    if((ok&h)!=h)return false;
 }
 return true;
}
struct Restore{
 int *p[6],v[6],n=0;
 ~Restore(){for(int i=0;i<n;i++)*p[i]=v[i];}
 bool push(int i,int j){
    for(int a=0;a<i;a++)for(int b=a+1;b<i;b++){
       int m=63-(1<<a)-(1<<b)-(1<<i)-(1<<j);
       int f=countr_zero((M)m),g=countr_zero((M)m&(m-1));
       p[n]=&allowed[f][g];v[n++]=allowed[f][g];
       if(!quad(a,b,i,j,f,g))return false;
    }
    return true;
 }
};
#include "../dense/core.h"
using LL=long long;
#include "../dense/lift.h"
#include "../dense/select.h"
void done(){
   total++;
   Core c;if(!c.run())return;
   ok++;Selection a(c);a.go();
}
int counts4(int i,int j,int k,int l){
   int w=0;auto &e=E[i][j],&f=E[i][k],&g=E[i][l];
   for(int h=0;h<e.n;h++)for(int t=0;t<f.n;t++){
      if(!(E[j][k].m>>(e.q[h]^f.q[t])&1))continue;
      for(int u=0;u<g.n;u++)w+= (E[j][l].m>>(e.q[h]^g.q[u]) & E[k][l].m>>(f.q[t]^g.q[u]) & 1);
   }
   return w;
}
bool test(int i,int j,int m){

   E[i][j]=all[m];
   if(i==1){
      int v=E[0][j].m;
      torus[j]=0;
      if(face01[v][m]<face[0][1][j])return false;
      if(delta[3+(1<<j)]<0){
         if(E[0][j].normals!=E[1][j].normals)return false;
         int f=countr_zero(M(E[0][j].normals));
         if(sh[f]!=1+(all[m].q[0]^all[m].q[1]^all[m].q[2]))return false;
         torus[j]=f;
         for(int a=2;a<j;a++)for(int b=a+1;b<j;b++)if(!(E[a][b].normals>>f&1))return false;
         if(j==5&&dot(f,E[2][3].s^E[2][4].s^E[3][4].s))return false;
      }
   }else if(i>=2){
      for(int h=2;h<i;h++){
         int q=(1<<h)+(1<<i)+(1<<j),u=E[h][i].m,v=E[h][j].m;
         if(delta[q]<0){
            int k=countr_zero(M(60-q));if(k>j)continue;
            int f=torus[k];assert(f);
            if(dot(f,all[u].s^all[v].s^all[m].s))return false;
         }
      }
   }
   for(int g=0;g<i;g++)for(int h=g+1;h<i;h++)if(counts4(g,h,i,j)<need[g][h][i][j])return false;
   return true;
}
void go(int i,int j,M stab){
 int sz=size0[i][j];assert(sz>=1&&sz<=3);
 U bits=an[sz][i>0][allowed[i][j]];
 for(int h=0;h<i;h++){
    if(delta[(1<<h)+(1<<i)+(1<<j)]<0)continue;
    bits&=adj[sz][face[h][i][j]][E[h][i].m][E[h][j].m];
 }
 for(;bits;bits&=bits-1){
    int m=opts[sz][1][countr_zero(bits)];
    if(i>=2){
        bool bad=false;
        for(int h=2;h<6;h++)if(h!=i&&h!=j&&delta[3+(1<<h)]<0){
           if(h>j)continue;assert(h<j&&torus[h]);
           if(!(all[m].normals>>torus[h]&1)){bad=true;break;}
        }
        if(bad)continue;
    }
    if(!test(i,j,m))continue;
    bool b=true;M nxt=0;
    for(M s=stab;s;s&=s-1){
       int t=countr_zero(s),v=sym[t][i==1][m];
       if(v<m){b=false;break;}
       if(v==m&&t)nxt|=1<<t;
    }
    if(!b)continue;
    Restore restore;if(!restore.push(i,j))continue;
    stats[i][j]++;
    if(i==3&&j==4&&stats[i][j]%500000==0)cout<<"partial "<<stats[i][j]<<" "<<total<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    if(i+1<j)go(i+1,j,nxt);
    else if(j<5)go(0,j+1,nxt);
    else done();
 }
}
int main(int argc,char**argv){
 init();ifstream f("cases.dat");assert(f);
 string s;int t=0;
 while(f>>s){
    t++;if(argc==3&&(t<atoi(argv[1])||t>atoi(argv[2])))continue;
    counts(s);E[0][1]=all[first];go(0,2,(1<<24)-1);
    cout<<"case "<<t<<" "<<s<<" "<<total<<" "<<ok<<" "<<full;
    for(int i=0;i<5;i++)cout<<" "<<liftstat[i];
    cout<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
 assert(t==1598&&argc==3);
 if(atoi(argv[1])==1){assert(atoi(argv[2])==23&&total==153138&&ok==105576&&full==62724);}
 else {assert(atoi(argv[1])==24&&atoi(argv[2])==1598&&total==445005&&ok==285065&&full==109904);}
 assert(liftstat[2]>0&&full==liftstat[0]+liftstat[1]+liftstat[2]&&!liftstat[3]&&!liftstat[4]);
 cout<<"PASS"<<endl;
}
