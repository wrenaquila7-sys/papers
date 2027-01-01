unsigned char J[1200][1200][256];
int ind[131072],jt[256][256],jf[64];
void init_join(){
 int n=0;
 for(int y=0;y<256;y++)for(int z=0;z<256;z++){
    int &u=jt[y][z];int best=65536;
    for(int t=0;t<8;t++){
       int v=permuted[y][t]*256+permuted[z][t];
       if(v<best)best=v,u=t;
    }
    for(int q=4;q<=scap[y][z];q++){int y0=65536*(q-4)+best;if(!ind[y0])ind[y0]=++n;}
 }
 assert(n<1200);
 ifstream f("../weak.dat",ios::binary);assert(f); cerr<<"indices "<<n<<endl;
 U key;int v;
 while(f.read((char*)&key,8)){ v=key&15;key>>=4;
    int i=ind[key>>25],j=ind[(key>>8)&131071],d=key&255;
    if(i&&j)J[i][j][d]=J[j][i][d]=v;
 }
 assert(f.eof());
 for(int i=1;i<=n;i++)for(int j=1;j<=n;j++)
    for(int d=1;d<256;d++)if(wt(d)<=4)
       for(int t=d;t;t&=t-1)J[i][j][d]=max(J[i][j][d],J[i][j][d^(t&-t)]);
}
int shift_id(int x,int y,int z,int q,int&t){
   y=tran[x][y];z=permuted[tran[x][z]][fix1[x]];
   t=jt[y][z];int id=ind[(q-4)*65536+256*permuted[y][t]+permuted[z][t]];assert(id);return id;
}
struct Bound{
   int a,b,c,d,r,q,s;
   bool check(){
      int x=edge(a,b).m,u,v;
      int i=shift_id(x,edge(a,c).m,edge(b,c).m,q,u);
      int j=shift_id(x,edge(a,d).m,edge(b,d).m,s,v);
      int h=permuted[tran[x][edge(c,d).m]][u^v];
      return J[i][j][h]>=r;
   }
};
vector<Bound> checks[6][6];
void build_check(){
   for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
      checks[i][j].clear();
      for(int k=j+1;k<6;k++)jf[(1<<i)+(1<<j)+(1<<k)]=face[i][j][k];
   }
   for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(typ[i][j]==5){
      int p=(1<<i)+(1<<j);
      for(int k=0;k<6;k++)if(!(p>>k&1)&&jf[p+(1<<k)]>=4)
      for(int l=k+1;l<6;l++)if(!(p>>l&1)&&jf[p+(1<<l)]>=4){
          array<int,4> u{i,j,k,l};sort(u.begin(),u.end());auto [a,b,c,d]=u;
          int r=need[a][b][c][d];
          if(r>=1)checks[c][d].push_back({i,j,k,l,r,jf[p+(1<<k)],jf[p+(1<<l)]});
      }
   }
}
