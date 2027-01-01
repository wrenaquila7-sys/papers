#include "match.cpp"
struct Set {
 int n=0; Shape v,w;
 int edge[20]; // triple indices of u,v,w
 int each[5]={};
 int rows[5][12]={};
 int vmax=0;
 int get(int l,int i)const{return rows[l][i];}
 int count(int l)const{return each[l];}
 bool operator<(const Set&b)const{
    if(n!=b.n)return n>b.n;
    if(v!=b.v||w!=b.w)return tie(v,w)<tie(b.v,b.w);
    return lexicographical_compare(edge,edge+n,b.edge,b.edge+b.n);
 }
 void add(int i,int j,int k){
    assert(n<20);
    edge[n++]=i*64+j*8+k; rows[i][each[i]++]=j;
    vmax=max(vmax,each[i]);
 }
 void put(Graph&g,int i)const{
     int l=g.m;
     g.add(0,i,v);g.add(1,i,w);
     for(int j=0;j<n;j++){int e=edge[j];g.face(e/64,l+e/8%8,l+v.n+e%8);}
 }
};
vector<Set> sets;
long long total[20],hist[20][6];
void minimal(const Match&m,int i,int mask,int l,int r){
    if(i==m.q){
      if(popcount((unsigned)l)<m.v.n||popcount((unsigned)r)<m.w.n)return;
      Set se{};se.v=m.v;se.w=m.w;
      for(int j=0;j<m.q;j++)if(mask>>j&1)se.add(m.a[j],m.b[j],m.c[j]);
      Graph g;g.add(0,1,U);se.put(g,2);
      total[se.n]++;
      if(g.bad(50))return;
      assert(se.vmax<=4&&se.n<=8);hist[se.n][se.vmax]++;sets.push_back(se);
      return;
    }
    minimal(m,i+1,mask,l,r);
    minimal(m,i+1,mask+(1<<i),l|1<<m.b[i],r|1<<m.c[i]);
}
void make_sets(){
 for(int i=1;i<8;i++)for(int j=1;j<8;j++){
    if(shapes[i].empty()||shapes[j].empty())continue;
    for(auto v:shapes[i])for(auto w:shapes[j]){
       if(big==5&&(v==U||w.neg().norm()==U))continue;
       int l[216],n=0;
       for(int y:v)for(int x:w)for(int u:U)l[n++]=y-u-x;
       sort(l,l+n);
       for(int k=0;k<n;){int z=k+1;while(z<n&&l[z]==l[k])z++;
         if(z-k>=max(v.n,w.n)){
            Match r(v,w+l[k]);auto g=r.graph();
            if(!g.bad())minimal(r,0,0,0,0);
         }
         k=z;
       }
    }
 }
 sets.push_back(Set{});
 sort(sets.begin(),sets.end());
 cout<<"total "<<sets.size()<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
 for(int j=1;j<20;j++)if(total[j]){
   cout<<j<<" "<<total[j]<<" : ";
   for(int x=1;x<=5;x++)cout<<hist[j][x]<<" ";
   cout<<endl;
 }
}
