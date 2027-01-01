#include "fast.h"
unordered_set<Code,Hash> list0[46];
struct Eval:Dual{
    long long mode[8]={};
    int rank(Desc &b){
       int d=0,r=0;
       for(int i=1;i<b.n;i++)for(int j=0;j<i;j++){
           auto &a=b.e[j][i];
           for(int k=1;k<a.n;k++){
              int u=indexof(a.a[k]-a.a[0])%3;
              r|=1<<u;assert(u>=0);
           }
       }
       return r;
    }
    bool exclude(Desc &b){
       int mask=rank(b);mode[0]++;
       if(pc(mask)<2)return false;
       mode[1]++;
       // Each transverse coordinate spans strictly less than one period.
       for(int d=0;d<3;d++)if(mask>>d&1){
          int y[6]={};
          for(int t=0;t<b.n;t++){
             bool ok=true;
             for(int i=0;i<b.n;i++)for(int j=0;j<b.n;j++)if(i!=j&&b.e[i][j].n){
                auto &a=b.e[i][j];
                int m=-10000;
                for(int v:a)m=max(m,d==0?Y(v):d==2?X(v):X(v)-Y(v));
                int u=y[i]+7*(1-m)-1;
                if(u<y[j])y[j]=u,ok=false;
             }
             if(ok)break;
             if(t==b.n-1){mode[2]++;return true;}
          }
       }
       size=0;
       for(int i=1;i<b.n;i++)for(int j=0;j<i;j++)for(int l:b.e[j][i])add({j,i,X(l),Y(l)});
       for(int i=b.n;i<6;i++)add({0,i,0,0});
       fill_n(tri,12,0);
       if(test(bit(size)-1,-1,22)){mode[3]++;return true;}
       return false;
    }
};
int main(int argc,char**argv){
  Desc a;a.seed();Eval ev;
  list0[6].insert(a.canon());
  int m=atoi(argv[1]);
  for(int i=6;i<=m;i++){
    long long cnt=0,live=0;
    cout<<i<<" "<<list0[i].size()<<flush;
    ofstream saved("g"+to_string(i),ios::binary);
    for(auto c:list0[i]){
        Desc b;b.decode(c);assert(b.ne==i);
        if(ev.exclude(b))continue;
        saved.write((char*)c.data(),30);
        live++;
        b.more([&]{
           if(b.ne>m || b.n>5)return;
           cnt++;
           list0[b.ne].insert(b.canon());
        });
    }
    cout<<" live "<<live<<" gen "<<cnt<<" diff "<<ev.mode[2]<<" dual "<<ev.mode[3]<<" time "<<1.*clock()/CLOCKS_PER_SEC<<endl;
    saved.close();assert(saved.good());list0[i].clear();
    assert(list0[i+1].size()<=1500000);
  }
}
