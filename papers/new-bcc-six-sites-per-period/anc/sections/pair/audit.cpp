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
U adj[6][8][256][256],an[6][2][256];
int valid[256][8];
int sym[24][256];
int allowed[6][6];
unsigned char tr[256][256][256];
bool torus[64];
int T,n[6],size0[6][6],need[6][6][6][6],face[6][6][6],delta[64];
long long total,ok,stats[6][6];
bool at_four(const Edge &x,const Edge &y,const Edge &z){
    if(x.n!=4)return true;
    if(y.n==4||z.n==4){
       if(y.n==4)return x.normals==y.normals;
       return x.normals==z.normals;
    }
    if(y.normals&x.normals)return true;
    if(z.normals&x.normals)return true;
    return false;
}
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
 int first=23;
 vector<int> masks;
 for(int m=0;m<256;m++)if(wt(m)<=4){
     all[m].set(m);
     int xo=0;for(int x=0;x<8;x++)if(m>>x&1)xo^=x;
     xorall[m]=xo;
     int t=ty[m]=wt(m)+(wt(m)==4&&xo);
     opts[t][1].push_back(m);
     if(!m||(wt(m)==3&&!xo)||(wt(m)!=3&&(m&1)))opts[t][0].push_back(m);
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
    bool bad=(h&&(!a||!b||!c));
    for(int l=h;l;l&=l-1)if(!dot(countr_zero(M(l)),offset))bad=true;
    if(bad)continue;
    int w=1;
    for(int j=0;j<x.n;j++)w+=wt(permuted[b][x.q[j]]&c);
    tr[a][b][c]=min(w,cap);
 }
 for(int sz=0;sz<=5;sz++){
    int i=0;
    for(int m:opts[sz][1]){
       U b=U(1)<<i++;
       for(int h=0;h<256;h++)if((h&all[m].normals)==all[m].normals){
          an[sz][1][h]|=b;
          if(find(opts[sz][0].begin(),opts[sz][0].end(),m)!=opts[sz][0].end())
             an[sz][0][h]|=b;
       }
       for(int u:masks)for(int v:masks)
          {
             for(int q=0;q<=6&&q<tr[u][v][m];q++)adj[sz][q][u][v]|=b;
             int h=all[u].normals&all[v].normals&all[m].normals;
             if(h&2&& !((all[u].s^all[v].s^all[m].s)&1)){
                int r=0;
                for(int v0:{u,v,m})for(int x=0;x<8;x++)if(v0>>x&1)r^=x;
                if(!r||wt(u)==4||wt(v)==4||sz==4)adj[sz][7][u][v]|=b;
             }
          }
    }
    assert(i<=64);
 }
 for(int f=1;f<8;f++)for(int a=0;a<256;a++)
   for(int g=1;g<8;g++)if(g==f||(wt(a)==4&&xorall[a])||(a&permuted[a][orth[f][g]]))valid[a][f]|=1<<g;
 int g=0;
 for(int i=1;i<8;i+=2)for(int j=2;j<8;j+=2)for(int k=2;k<8;k+=2)if(j!=k){
    for(int m:masks)for(int x=0;x<8;x++)if(m>>x&1)sym[g][m]|=1<<((x&1?i:0)^(x&2?j:0)^(x&4?k:0));
    g++;
 }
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
       int m=(1<<i)+(1<<j)+(1<<k);int b=s[h++];
       torus[m]=torus[63-m]=b>='a';
       delta[m]=delta[63-m]=b>='a'?b-'a'-2:b-'0';
   }
   for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
      int m=(1<<i)+(1<<j)+(1<<k);
      face[i][j][k]=size0[i][j]+size0[i][k]+size0[j][k]-5-delta[m];
      assert(face[i][j][k]>=0&&face[i][j][k]<=(torus[m]?9:6));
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
    if(ok==(1<<f))continue;int t=plane[f],r=permuted[t][q.s];
    int active=0;
    for(int j=0;j<p.n;j++){
       int u=p.q[j];
       int v=m&permuted[edge(b,c).m][u],w=n&permuted[edge(b,d).m][u];
       if(((t&v)||(r&w))&&((~t&v)||(~r&w)))active|=1<<u;
    }
    ok&=valid[active][f];
    if(!ok)return 0;
 }
 return ok;
}
int quad(int a,int b,int c,int d,int ok){
 for(int j=0;j<3;j++){
    ok=limit_pair(a,b,c,d,ok);if(!ok)return 0;
    ok=limit_pair(c,d,a,b,ok);if(!ok)return 0;
    int v=b;b=c;c=d;d=v;
 }
 return ok;
}
#include "../../paired/core.h"
using LL=long long;
#include "../../plane/large.h"
#include "../../paired/select.h"

int pattern(int a,int b,int c){
 int mask=0;int s=0;
 for(int x:{2,4,6})for(int y:{2,4,6})if(x!=y){
   int o=a&permuted[b][x]&permuted[c][y];
   if(o&85)mask|=1<<s;
   if(o&170)mask|=64<<s;
   s++;
 }
 return mask;
}
int apex[6],covered[6];
bool check_apex(int i){
    int t=(i<3?3:0);
    int a=edge(i,t).m,b=edge(i,t+1).m,c=edge(i,t+2).m;
    int p=pattern(a,b,c);covered[i]=p;
    int z=wt(p);
    int K=face[t][t+1][t+2]-6;
    if(z<apex[i]){
       if(!K||z+2*K<apex[i])return false;
       int w[3]={};
       for(int x:{2,4,6}){
          w[0]=max(w[0],wt(a&b&permuted[c][x]));
          w[1]=max(w[1],wt(a&c&permuted[b][x]));
          w[2]=max(w[2],wt(b&c&permuted[a][x]));
       }
       int l=0;for(int x=0;x<3;x++)if(edge(t+(x==2),t+(x==0?1:2)).n==4)l+=min(2,w[x]);
       if(z+l<apex[i])return false;
    }
    if(i%3==2&&(p|covered[i-1]|covered[i-2])!=4095)return false;
    return true;
}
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

struct Cache{uint64_t key=0; int ok=-1,cap=0;};
Cache memory[1<<21];
struct Restore{
 int *p[4],v[4],n=0;
 ~Restore(){for(int i=0;i<n;i++)*p[i]=v[i];}
 bool push(int i,int j){
    for(int a=0;a<i;a++)for(int b=3;b<j;b++){
       int f=3-a-i,g=12-b-j;
       int &ok=allowed[f][g];
       uint64_t key=(M(E[a][b].m)<<24u)|(E[a][j].m<<16u)|(E[i][b].m<<8u)|E[i][j].m;
       key=key*4+2*(E[a][i].n==4)+(E[b][j].n==4);
       auto &c=memory[(key*11400714819323198485ULL)>>(64-21)];
       if(c.key!=key||c.ok<0){
          c.key=key;c.cap=counts4(a,i,b,j);c.ok=quad(a,i,b,j,254);
       }
       if(c.cap<need[a][i][b][j])return false;
       if(typ[f][g]==5)continue;
       int h=ok&c.ok;if(!h)return false;
       if(g<j||(g==j&&f<i)){
          int z=E[f][g].normals;
          if((z&h)!=z)return false;
       }else if(!an[typ[f][g]][1][h])return false;
       p[n]=&ok;v[n++]=ok;ok=h;
    }
    return true;
 }
};
U row[8][256][256][6]; bool built[8][256][256][6];
int shape[2];
U legal(int a,int b,int c,int t){
   int s=shape[a/3];
   int m=E[min(a,t)][max(a,t)].m;
   int n=E[min(b,t)][max(b,t)].m;
   int sz=typ[c][t];
   U &w=row[s][m][n][sz];
   if(!built[s][m][n][sz]){
      built[s][m][n][sz]=true;
      Edge &x=edge(c,t),old=x;
      int j=0;
      for(int u:opts[sz][1]){
         x=all[u];
         if(quad(a,b,c,t,2))w|=U(1)<<j;
         j++;
      }
      x=old;
   }
   return w;
}
int comp[6][6],chosen[36]={};
int root(int a){return comp[a/6][a%6];}
void tie2(int a,int b){
 a=root(a);b=root(b);
 for(auto &v:comp)for(int &h:v)if(h==b)h=a;
}
bool group(){
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)comp[i][j]=min(i,j)*6+max(i,j);
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)if(face[i][j][k]>=5&&!torus[(1<<i)+(1<<j)+(1<<k)]){
    int x[3],u=0;
    for(int h:{6*i+j,6*i+k,6*j+k})if(typ[h/6][h%6]==4)x[u++]=h;
    assert(u<=2);if(u==2)tie2(x[0],x[1]);
 }
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)
   if(!torus[(1<<i)+(1<<j)+(1<<k)]&&face[i][j][k]&&comp[i][j]==comp[i][k]&&comp[i][j]==comp[j][k])return false;
 return true;
}
struct Set{
 int &x,old;
 Set(int a,int y):x(chosen[a]),old(x){x=y;}
 ~Set(){x=old;}
};
int query(int i,int j,int k){return torus[(1<<i)+(1<<j)+(1<<k)]?7:face[i][j][k];}
U cover[256][256][6][13]; bool generated[256][256][6];
U possibles(int m,int n,int sz,int required){
  auto &w=cover[m][n][sz];
  if(!generated[m][n][sz]){
     generated[m][n][sz]=true;
     int i=0;for(int r:opts[sz][1])w[wt(pattern(m,n,r))]|=U(1)<<i++;
     for(i=11;i>=0;i--)w[i]|=w[i+1];
  }
  return w[min(12,max(0,required))];
}
U left(int a,int b,int c,int t){
   int m=edge(a,t).m,n=edge(b,t).m,sz=typ[c][t];
   int u=query(min(a,t),t<a?a:c,max(c,t));
   int v=query(min(b,t),t<b?b:c,max(c,t));
   U w=adj[sz][u][m][E[a][c].m]&adj[sz][v][n][E[b][c].m];
   if(!w)return 0;
   w&=legal(a,b,c,t);
   if(!w)return 0;
   return w&possibles(m,n,sz,apex[t]-2*(face[a][b][c]-6));
}
int score(int x){
   int a=x>=3?0:3,b=a+1,c=a+2;
   int u=query(min(a,x),x<a?a:b,max(b,x));
   int v=query(min(a,x),x<a?a:c,max(c,x));
   int w=query(min(b,x),x<b?b:c,max(c,x));
   int A=typ[a][x],B=typ[b][x],C=typ[c][x];
   int k=shape[a/3];
   int q=apex[x]-2*(face[a][b][c]-6);
   static unordered_map<unsigned,int>memo;
   unsigned key=(((((((k*6+A)*6+B)*6+C)*8+u)*8+v)*8+w)*32+max(0,q));
   auto it=memo.find(key);if(it!=memo.end())return it->second;
   int h=0;
   for(int m:opts[A][1])if(!A||an[A][0][254]>>(find(opts[A][1].begin(),opts[A][1].end(),m)-opts[A][1].begin())&1){
      edge(a,x)=all[m];
      U y=adj[B][u][m][E[a][b].m];
      for(;y;y&=y-1){
         int n=opts[B][1][countr_zero(y)];
         edge(b,x)=all[n];
         h+=popcount(left(a,b,c,x));
      }
   }
   return memo[key]=max(1,h*int(opts[A][1].size())/max(1,int(opts[A][0].size())));
}
void setup(){
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(i/3==j/3)E[i][j]=all[size0[i][j]==4?85:84];
  for(int i=0;i<3;i++){
     apex[3+i]=need[0][1][2][3+i];
     apex[i]=need[i][3][4][5];
  }
  for(int h:{0,3})shape[h/3]=4*(size0[h][h+1]-3)+2*(size0[h][h+2]-3)+size0[h+1][h+2]-3;
}
void plan(){
   setup();
   for(int a=0;a<3;a++)for(int b=3;b<6;b++)if(!size0[a][b])return;
   int p[6]={0,1,2,3,4,5};int d[6];
   for(int i=0;i<6;i++)d[i]=score(i);
   for(int i:{0,3})sort(p+i,p+i+3,[&](int x,int y){return d[x]<d[y];});
   if(LL(d[p[0]])*d[p[1]]<LL(d[p[3]])*d[p[4]])for(int x=0;x<3;x++)swap(p[x],p[x+3]);
   if(size0[p[0]][p[3]]!=3){
      for(int a=1;a<3;a++)if(size0[p[a]][p[3]]==3){swap(p[0],p[a]);break;}
   }
   string s;
   for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)s+=char('0'+typ[p[i]][p[j]]);
   for(int i=1;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
      int m=(1<<p[i])+(1<<p[j])+(1<<p[k]);
      s+=char((torus[m]?'a'+2:'0')+delta[m]);
   }
   counts(s);setup();
}
void go(int i,int j,M stab,int normals){
 int sz=typ[i][j];assert(sz>=0&&sz<=5);
 U bits=an[sz][!(i==0&&j==3)][allowed[i][j]];
 for(int h=0;h<i;h++)bits&=adj[sz][query(h,i,j)][E[h][i].m][E[h][j].m];
 for(int h=3;h<j;h++)bits&=adj[sz][query(i,h,j)][E[i][h].m][E[h][j].m];
 if(!bits)return;
 if(i==2)bits&=left(0,1,2,j);
 if(j==5)bits&=left(3,4,5,i);
 for(;bits;bits&=bits-1){
    int m=opts[sz][1][countr_zero(bits)];
    int h0=comp[i][j];if(chosen[h0]&&chosen[h0]!=all[m].normals)continue;
    int h1=normals|(sz==4?all[m].normals:0);if(wt(h1)>3)continue;
    Set fixed(h0,all[m].normals);
    E[i][j]=all[m];
    if(i==2&&!check_apex(j))continue;
    if(i==2&&j==4&&wt(covered[3]|covered[4])+apex[5]<12)continue;
    if(j==4&&!(left(3,4,5,i)&an[typ[i][5]][1][allowed[i][5]]))continue;
    if(i==1&&!left(0,1,2,j))continue;
    if(j==5&&!check_apex(i))continue;
    if(j==5&&i==1&&wt(covered[0]|covered[1])+apex[2]<12)continue;
    bool b=true;M nxt=0;
    for(M s=stab;s;s&=s-1){
       int t=countr_zero(s),v=sym[t][m];
       if(v<m){b=false;break;}
       if(v==m&&t)nxt|=1<<t;
    }
    if(!b)continue;
    Restore restore;if(!restore.push(i,j))continue;
    stats[i][j]++;
    if(i==2&&j==3&&stats[i][j]%500000==0)cout<<"partial "<<stats[i][j]<<" "<<total<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    if(i<2)go(i+1,j,nxt,h1);
    else if(j<5)go(0,j+1,nxt,h1);
    else done();
 }
}
int main(int argc,char**argv){
 assert(argc>=2);init();ifstream f(argv[1]);assert(f);
 string s;int t=0;
 while(f>>s){
    t++;if(argc==4&&(t<atoi(argv[2])||t>atoi(argv[3])))continue;
    counts(s);if(!group())continue;assert(size0[0][3]&&size0[0][4]&&size0[0][5]);
    plan();assert(group());
    for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(a/3==b/3)chosen[comp[a][b]]=2;
    go(0,3,(1<<24)-1,(shape[0]||shape[1])?2:0);
    for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(a/3==b/3)chosen[comp[a][b]]=0;
    if(t<=10||t%1000==0)cout<<"case "<<t<<" "<<s<<" "<<total<<" "<<ok<<" "<<full;
    if(t>10&&t%1000)continue;for(int i=0;i<5;i++)cout<<" "<<liftstat[i];
    cout<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
 {
    assert(t>0&&full==liftstat[0]+liftstat[1]+liftstat[2]&&!liftstat[3]&&!liftstat[4]);
    cout<<"done "<<t<<" "<<total<<" "<<ok<<" "<<full<<" "<<liftstat[0]<<" "<<liftstat[1]<<" "<<liftstat[2]<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    cout<<"PASS anchored parity"<<endl;
 }
}
