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
vector<int> opts[6][2];
using U=uint64_t;
U adj[6][7][256][256],an[6][2][256];
int first;
int sym[24][2][256];
int allowed[6][6];
unsigned char tr[256][256][256];
int T,n[6],size0[6][6],need[6][6][6][6],face[6][6][6],delta[64];
long long total,ok,stats[6][6];
bool at_four(const Edge &x,const Edge &y,const Edge &z){
    if(x.n!=4)return true;
    if(y.n==4||z.n==4){
       if(y.n==4)return x.normals==y.normals;
       return x.normals==z.normals;
    }
    int f=countr_zero(M(x.normals));
    if(y.normals&x.normals)return true;
    if(z.normals&x.normals)return true;
    if(y.n!=3||z.n!=3)return false;
    int a=countr_zero(M(y.normals)),b=countr_zero(M(z.normals));
    return false;
}
int nonmin[256][256];
int ty[256],scap[256][256],tran[256][256],fix1[256];
int xorall[256];
int anchored(int x,int y,int z){
   assert(ty[x]==5);return max(1,scap[tran[x][y]][permuted[tran[x][z]][fix1[x]]]);
}
void init(){
 for(int a=1;a<8;a++)for(int b=0;b<8;b++)if(!dot(a,b))plane[a]|=1<<b;
 for(int a=1;a<8;a++)for(int b=1;b<8;b++)if(a!=b)orth[a][b]=countr_zero(M(plane[a]&plane[b]&254));
 for(int x=0;x<256;x++)for(int v=0;v<8;v++)for(int i=0;i<8;i++)if(x>>i&1)
    permuted[x][v]|=1<<(i^v);
 first=23;
 vector<int> masks;
 for(int m=1;m<256;m++)if(wt(m)<=4){
     all[m].set(m);
     int xo=0;for(int x=0;x<8;x++)if(m>>x&1)xo^=x;
     xorall[m]=xo;
     int t=ty[m]=wt(m)+(wt(m)==4&&xo);
     opts[t][1].push_back(m);
     if((wt(m)==3&&!xo)||(wt(m)!=3&&(m&1)))opts[t][0].push_back(m);
     masks.push_back(m);
 }
 ifstream src("../fcap");assert(src);
 int a,b,h;while(src>>a>>b>>h)scap[a][b]=h;
 for(int x:masks)if(ty[x]==5){
    auto &p=all[x];fix1[x]=0;
    int value[8];fill(value,value+8,-1);
    for(int t=0;t<8;t++){
       int u=0;for(int i=0;i<3;i++)if(t>>i&1)u^=p.q[i+1]^p.q[0];
       assert(value[u]<0);value[u]=t;
    }
    fix1[x]=value[p.q[0]];
    for(int y:masks)for(int t=0;t<8;t++)if(y>>t&1)tran[x][y]|=1<<value[t];
    assert(permuted[tran[x][x]][fix1[x]]==first);
 }
 for(int a:masks)for(int b:masks)for(int c:masks){
    auto &x=all[a],&y=all[b],&z=all[c];
    int cap=100;
    if(ty[a]==5||ty[b]==5||ty[c]==5){
       if(ty[a]==5)cap=min(cap,1+anchored(a,b,c));
       if(ty[b]==5)cap=min(cap,1+anchored(b,c,a));
       if(ty[c]==5)cap=min(cap,1+anchored(c,a,b));
    }else if(!at_four(x,y,z)||!at_four(y,z,x)||!at_four(z,x,y))
          cap=min(5,x.n+y.n+z.n-5);
    int h=x.normals&y.normals&z.normals;
    int offset=x.s^y.s^z.s;
    bool bad=false;
    for(int l=h;l;l&=l-1)if(!dot(countr_zero(M(l)),offset))bad=true;
    if(bad)continue;
    int w=1;
    for(int j=0;j<x.n;j++)w+=wt(permuted[b][x.q[j]]&c);
    tr[a][b][c]=min(w,cap);
 }
 for(int sz=1;sz<=5;sz++){
    int i=0;
    for(int m:opts[sz][1]){
       U b=U(1)<<i++;
       for(int h=0;h<256;h++)if((h&all[m].normals)==all[m].normals){
          an[sz][1][h]|=b;
          if(find(opts[sz][0].begin(),opts[sz][0].end(),m)!=opts[sz][0].end())
             an[sz][0][h]|=b;
       }
       for(int u:masks)for(int v:masks)
          for(int q=0;q<=6&&q<tr[u][v][m];q++)adj[sz][q][u][v]|=b;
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
 assert(g==24);
}
int typ[6][6];
void counts(const string &s){
   assert(s.size()==25);
   T=-6;int h=0;
   fill(n,n+6,0);
   for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
      int t=s[h++]-'0';typ[i][j]=typ[j][i]=t;t=min(t,4);size0[i][j]=size0[j][i]=t;
      n[i]+=t;n[j]+=t;T+=t;allowed[i][j]=254;
   }
   for(int i=1;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
       int m=(1<<i)+(1<<j)+(1<<k);delta[m]=delta[63-m]=s[h++]-'0';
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
#include "weak.h"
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
       if(!(active&permuted[active][D])&&!(D==xorall[p.m]&&active==p.m&&p.n==4))ok^=1<<g;
    }
    if(!ok)return 0;
 }
 return ok;
}
bool quad(int a,int b,int c,int d,int f,int g){
 if(typ[f][g]==5)return true;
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
#include "../../dense/core.h"
using LL=long long;
#include "../../plane/large.h"
#include "../../dense/select.h"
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
   for(auto&v:checks[i][j])if(!v.check())return false;
   for(int g=0;g<i;g++)for(int h=g+1;h<i;h++)if(counts4(g,h,i,j)<need[g][h][i][j])return false;
   return true;
}
int comp[6][6],chosen[36]={};
int root(int a){return comp[a/6][a%6];}
void tie2(int a,int b){
 a=root(a);b=root(b);
 for(auto &v:comp)for(int &h:v)if(h==b)h=a;
}
bool group(){
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)comp[i][j]=min(i,j)*6+max(i,j);
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)if(face[i][j][k]>=5){
    int x[3],u=0;
    for(int h:{6*i+j,6*i+k,6*j+k})if(typ[h/6][h%6]==4)x[u++]=h;
    assert(u<=2);if(u==2)tie2(x[0],x[1]);
 }
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)
   if(face[i][j][k]&&comp[i][j]==comp[i][k]&&comp[i][j]==comp[j][k])return false;
 return true;
}
struct Set{
 int &x,old;
 Set(int a,int y):x(chosen[a]),old(x){x=y;}
 ~Set(){x=old;}
};
void go(int i,int j,M stab,int shifts,int normals){
 int sz=typ[i][j];assert(sz>=1&&sz<=5);
 U bits=an[sz][i>0][allowed[i][j]];
 for(int h=0;h<i;h++)
    bits&=adj[sz][face[h][i][j]][E[h][i].m][E[h][j].m];
 for(;bits;bits&=bits-1){
    int m=opts[sz][1][countr_zero(bits)];
    int h0=comp[i][j];if(chosen[h0]&&chosen[h0]!=all[m].normals)continue;
    int h1=normals|(sz==4?all[m].normals:0);if(wt(h1)>3)continue;
    Set fixed(h0,all[m].normals);
    if(i==1&&nonmin[shifts][m])continue;
    if(!test(i,j,m))continue;
    int keep=shifts;
    if(i==1)for(int y=shifts;y;y&=y-1){
       int h=countr_zero(M(y));if(permuted[m][h]!=m)keep^=1<<h;
    }
    bool b=true;M nxt=0;
    for(M s=stab;s;s&=s-1){
       int t=countr_zero(s),v=sym[t][i==1||j==1][m];
       if(v<m){b=false;break;}
       if(v==m&&t)nxt|=1<<t;
    }
    if(!b)continue;
    Restore restore;if(!restore.push(i,j))continue;
    stats[i][j]++;
    if(i==3&&j==4&&stats[i][j]%500000==0)cout<<"partial "<<stats[i][j]<<" "<<total<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    if(i+1<j)go(i+1,j,nxt,keep,h1);
    else if(j<5)go(0,j+1,nxt,keep,h1);
    else done();
 }
}
#include "sort.h"
int main(int argc,char**argv){
 assert(argc>=2);init();init_join();prepare();ifstream f(argv[1]);assert(f);
 string s;int t=0;
 while(f>>s){
    t++;if(t%50==1)cerr<<t<<" "<<total<<" "<<ok<<" "<<full<<" "<<visited<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;if(argc==4&&(t<atoi(argv[2])||t>atoi(argv[3])))continue;
    s=arrange(s);if(s.empty())continue;if(argc==3){cout<<s<<"\n";continue;}
    counts(s);build_check();assert(typ[0][1]==5);if(!group())continue;E[0][1]=all[first];
    Set fixed(comp[0][1],all[first].normals);
    go(0,2,(1<<24)-1,0,0);
    if(t%200==0)cout<<"case "<<t<<" "<<s<<" "<<total<<" "<<ok<<" "<<full;
    if(t%200)continue;for(int i=0;i<5;i++)cout<<" "<<liftstat[i];
    cout<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
 for(int j=2;j<6;j++){for(int i=0;i<j;i++)cerr<<stats[i][j]<<" ";cerr<<endl;}
 {
    assert(t>0&&full==liftstat[0]+liftstat[1]+liftstat[2]&&!liftstat[3]&&!liftstat[4]);
    cout<<"done "<<t<<" "<<total<<" "<<ok<<" "<<full<<" "<<liftstat[0]<<" "<<liftstat[1]<<" "<<liftstat[2]<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    cout<<"PASS independent parity"<<endl;
 }
}
