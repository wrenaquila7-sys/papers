#include "../six/match.cpp"
#include "../independent/enhanced.h"
struct Arm{
   Shape v,w;int a,b,q;
   int l[5],r[5],s[5];
   void read(istream&f,int x,int y,unsigned long long m){
     a=x;b=y;
     v.n=popcount(unsigned(x));w.n=popcount(unsigned(y));
     for(auto &t:v)f>>t;
     for(auto &t:w)f>>t;
     assert(f);
     Match t(v,w);int p=0;
     for(int i=0;i<t.q;i++){
       int e=t.a[i],u=t.b[i],h=par(U[e])*8+par(v[u]);
       if(m>>h&1){
          assert(p<5);
          l[p]=e;r[p]=u;s[p]=t.c[i];
          m^=1ULL<<h;p++;
       }
     }
     assert(p==q&&!m);
   }
   void add(Graph&g,int y){
      g.add(0,y,v);g.add(1,y,w);
      for(int i=0;i<q;i++)
         g.face(l[i],g.offset[g.l-2]+r[i],g.offset[g.l-1]+s[i]);
   }
};
vector<Arm> records;
int stab[256][256],shift0[256][256],per[256][8],sym[24][2][256];
void init(){
 for(int t=0;t<256;t++)for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(t>>j&1)
     per[t][i]|=1<<(i^j);
 for(int x=0;x<256;x++)for(int y=0;y<256;y++){
    int &u=shift0[x][y];int best=1<<16,k=0;
    for(int h=0;h<8;h++){
       int v=256*per[x][h]+per[y][h];
       if(v<best)u=h,best=v,k=0; if(v==256*x+y)stab[x][y]|=1<<h;
       if(v==best)k++;
    }
 }
 int g=0;
 int t[4]={0,1,2,4};
 do{
    int i=t[0]^t[1],j=t[0]^t[2],k=t[0]^t[3];
    for(int m=0;m<256;m++)for(int x=0;x<8;x++)if(m>>x&1){
        int y=(x&1?i:0)^(x&2?j:0)^(x&4?k:0);
        sym[g][0][m]|=1<<y;
        sym[g][1][m]|=1<<(y^t[0]);
    }
    g++;
 }while(next_permutation(t,t+4));
}
using Key=uint64_t;
unordered_map<Key,unsigned char> found;
long long stats[12][8];
void emit(Arm&x,Arm&y,int d,int r){
   for(int g=0;g<24;g++)for(int j=0;j<2;j++){
      int l=sym[g][0][j?x.b:x.a],m=sym[g][1][j?x.a:x.b];
      int z=sym[g][0][j?y.b:y.a],w=sym[g][1][j?y.a:y.b];
      int s=shift0[l][m],t=shift0[z][w];
      int a=65536*(x.q-4)+256*per[l][s]+per[m][s],b=65536*(y.q-4)+256*per[z][t]+per[w][t];
      for(int e=stab[l][m];e;e&=e-1)for(int f=stab[z][w];f;f&=f-1){ int k=per[sym[g][0][d]][s^t^countr_zero(unsigned(e))^countr_zero(unsigned(f))];
      Key key=(Key(min(a,b))<<25)|(max(a,b)<<8)|k;
      if(found[key]<r)found[key]=r;}
   }
}
void pairtest(Arm&x,Arm&y){
   int i[25],j[25],d[25],n=0;
   for(int a=0;a<x.q;a++)for(int b=0;b<y.q;b++)if(x.l[a]==y.l[b]){
       int h=y.v[y.r[b]]-x.v[x.r[a]];
       assert(h==y.w[y.s[b]]-x.w[x.s[a]]);
       i[n]=a;j[n]=b;d[n++]=h;
   }
   assert(n<=16);
   if(n<1)return;
   Graph g;g.add(0,1,U);
   x.add(g,2);y.add(g,3);stats[0][0]++;
   if(g.bad(30))return;
   stats[0][1]++;
   int keep[256]={};
   for(int m=(1<<n)-1;m;m--){
      int r=popcount(unsigned(m));if(r<1||r>2*min(x.q,y.q))continue;
      Shape D;int p=0;bool ok=true;
      for(int l=m;l;l&=l-1){
         int h=d[countr_zero(unsigned(l))];
         if(D.contains(h))continue;
         int b=1<<par(h);
         if((p&b)||D.n>=4){ok=false;break;}
         p|=b;D[D.n++]=h;
      }
      if(!ok||keep[p]>=r||!valid(D))continue;
      stats[r][0]++;
      Graph a=g;a.add(2,3,D);
      for(int l=m;l;l&=l-1){
         int h=countr_zero(unsigned(l)),c=i[h],e=j[h];
         int k=find(D.begin(),D.end(),d[h])-D.begin();
         assert(k<D.n);
         a.tet(x.l[c],a.offset[1]+x.r[c],a.offset[3]+y.r[e],a.offset[2]+x.s[c],a.offset[4]+y.s[e],a.offset[5]+k);
      }
      if(a.bad(16))continue;
      stats[r][1]++;
      if(r>=3&&Extended(a).extra(48))continue;
      stats[r][2]++;keep[p]=r;
   }
   for(int m=1;m<256;m++)if(keep[m])emit(x,y,m,keep[m]);
}
int main(){
 init();anchor=big=4;gen();
 ifstream f("shapes");int a,b,q;
 unsigned long long m;
 while(f>>a>>b>>q>>m){
    if(q>=4){Arm x;x.q=q;x.read(f,a,b,m);records.push_back(x);}
    else {string s;getline(f,s);}
 }
 assert(records.size()==9600);
 for(int i=0;i<records.size();i+=48){
     for(int j=i;j<records.size();j++)pairtest(records[i],records[j]);
     cerr<<i<<" "<<found.size()<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
 for(int i=0;i<11;i++){
    cout<<i;for(int j=0;j<3;j++)cout<<" "<<stats[i][j];cout<<endl;
 }
 Key z0; ofstream o("weak.dat",ios::binary);
 for(auto [z,r]:found){ z0=(z<<4)|r; o.write((char*)&z0,8); }
}
