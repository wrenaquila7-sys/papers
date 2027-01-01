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
int wallLim=9;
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
    void labels(int k){
       int h=0;
       for(int i=0;i<8;i++){
          col[i]=i==k?0:i==7?k:h++;
          X[i]=i==k||i==k+1;
       }
       assert(h==6);
    }
    void push(int i,int j,int x,int y){
        auto e=Edge{i,j,x,y}.norm();i=e.a;j=e.b;
        assert(n<40&&i!=j);
        E[n]=e;
        fill_n(row[n],7,0);row[n][j-1]=1;if(i)row[n][i-1]=-1;row[n][5]=e.x;row[n][6]=e.y;n++;
    }
    M um=0,used=0;
    bool fit(M y){
        n=0;
        for(M pass:{rim,y}){
           FOR(t,pass){
              int k=lo(t);auto e=es[k];int i=e.a,j=e.b;
              if(col[i]==col[j])return false;
              auto b=Edge{col[i],col[j],X[j]-X[i],0}.norm();
              bool done=false;
              for(int w=0;w<n;w++)if(E[w]==b){
                 if(pass!=rim)return false;
                 idx[k]=w;done=true;break;
              }
              if(done)continue;
              idx[k]=n;push(col[i],col[j],X[j]-X[i],0);
           }
        }
        um=bit(7)-1;used=bit(n)-1;
        for(int i=0;i<n;i++){
           int ct=1;
           for(int j=i+1;j<n;j++)if(E[i].a==E[j].a&&E[i].b==E[j].b){
               assert(E[i]!=E[j]);
               if(++ct>(i<7?2:3))return false;
           }
        }
        return true;
    }
    #include "nosecond.h"
    void run(M y,int which){
       int k=pc(y);
       auto z=total[k];z[1]++;
       labels(which);if(!fit(y))return;
       if(!blocks())return;z[2]++;
       if(dual(0,used,um,0,64))return;
       z[3]++;
       outer(y,z,which);
    }
};
int main(int argc,char**argv){
 if(argc>1)wallLim=atoi(argv[1]);
 assert(8<=wallLim&&wallLim<=13);
 cout<<"walls "<<wallLim<<endl;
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
 for(M y=0;y<bit(20);y++){
    if(pc(y)<10)continue;
    M need=y|rim;
    for(auto q:QL)if(!(q.mask&~(y|rim)))need&=~(q.chg|q.mask&rim);
    if(need)continue;
    for(int which:{2,3}){
        if(rotateSet(y,which,-1)<y)continue;
        if(y&(ed(0,which)|ed(which+1,7)))continue;
        total[pc(y)][0]++;
        Work a;a.run(y,which);
    }
 }
 for(int k=10;k<=20;k++){
    cout<<k;for(int i=0;i<12;i++)cout<<" "<<total[k][i];
    cout<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
}
