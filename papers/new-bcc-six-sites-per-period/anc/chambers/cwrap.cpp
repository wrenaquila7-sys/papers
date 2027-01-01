#include "support.h"
#include "qcone.h"
int id[8][8];
Edge es[32];
M rim=0;
M ed(int i,int j){assert(i!=j);return bit(id[i][j]);}
M rotateSet(M y,int r,int s){
    M a=0;
    FOR(t,y){
       auto e=es[lo(t)];
       a|=ed((s*e.a+8+r)%8,(s*e.b+8+r)%8);
    }
    return a;
}
struct Quad{M mask,chg;};
vector<Quad> QL;M crosses[28]={};
long long total[32][32]={};
vector<M> triangs;
int wallLim,wallLow=9,wallHigh=12,code=0;
vector<M> polys(int i,int j){
    if(j-i<2)return {0};
    vector<M> ans;
    for(int k=i+1;k<j;k++)for(auto a:polys(i,k))for(auto b:polys(k,j))
        ans.push_back((a|b|ed(i,k)|ed(j,k))&~rim);
    return ans;
}
struct Work:Test{
    Edge E[40];int idx[28]={},col[8]={},X[8]={},Y[8]={};
    M baseUM;
    void push(int i,int j,int x,int y){
        auto e=Edge{i,j,x,y}.norm();i=e.a;j=e.b;
        assert(n<40&&i!=j);
        E[n]=e;
        fill_n(row[n],7,0);row[n][j-1]=1;if(i)row[n][i-1]=-1;row[n][5]=e.x;row[n][6]=e.y;n++;
    }
    M um=0,used=0;

    #include "cverify.h"
    void run(int k,int*h){
       kk=k;
       set<Edge> edges; int a=0;
       for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,a++)if(h[a]){
          int c=h[a]>24?2:1,d=h[a]-16*c;
          for(int t=0;t<c;t++)edges.insert({i,j,d+t,0});
       }
       for(int i=0;i<6;i++){
          int j=(i==k-1||i==5)?i-len(i)+1:i+1;
          push(i,j,j<i,0);
          assert(edges.erase(E[i]));
       }
       for(auto v:edges)push(v.a,v.b,v.x,0);
       um=bit(6)-1;
       auto z=total[n-6];z[0]++;
       if(!blocks())return;
       z[1]++;
       totalN=n;
       for(int b:{0,k}){
           int g=len(b);if(g<3)continue;
           int c=0;
           for(int j=0;j<g;j++)if(match({b+j,b+(j+2)%g,(j+2)/g,0})>=0)c++;
           if(c==g)return;
       }
       z[2]++;
       outer(z);
    }
};
int main(int argc,char**argv){
 int begin=1,end=1000000;
 if(argc>1)wallLow=atoi(argv[1]);
 if(argc>2)wallHigh=atoi(argv[2]);
 if(argc>3)begin=atoi(argv[3]);
 if(argc>4)end=atoi(argv[4]);
 assert(8<=wallLow&&wallLow<=wallHigh&&wallHigh<=12);
 cout<<"walls "<<wallLow<<" through "<<wallHigh<<endl;
 int k=0;
 for(int r=0;r<=1;r++)for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
    if((j==i+1||j-i==7)!=r)continue;
    id[i][j]=id[j][i]=k;es[k++]={i,j,0,0};
    if(r)rim|=ed(i,j);
 }
 for(int a=0;a<8;a++)for(int b=a+1;b<8;b++)for(int c=b+1;c<8;c++)for(int d=c+1;d<8;d++){
     M f=ed(a,c)|ed(b,d);
     crosses[id[a][c]]|=ed(b,d);
     crosses[id[b][d]]|=ed(a,c);
     QL.push_back({f|ed(a,b)|ed(b,c)|ed(c,d)|ed(a,d),f});
 }
 triangs=polys(0,7);assert(triangs.size()==132);

 while(true){
    int k,h[15];if(!(cin>>k))break;
    for(int &v:h)assert(cin>>v);
    if(++code<begin)continue;
    if(code>end)break;
    Work x;x.run(k,h);
    if(code%1000==0)cerr<<code<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
 long long all=0;
 for(int k=12;k<=24;k++){
    cout<<k;for(int i=0;i<12;i++)cout<<" "<<total[k][i];
    all+=total[k][11];
    cout<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
 cerr<<"open total "<<all<<endl;assert(!all);
}
