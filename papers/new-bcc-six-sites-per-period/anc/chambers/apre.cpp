
#include "support.h"
#include "qcone.h"
int cut,wrap,interior,N=9,wallLow=12,wallHigh=12,code;
long long cnt[40]={};
struct Pt{
   int i,x,y;
   auto operator<=>(const Pt&) const=default;
};
Edge edge(Pt u,Pt v){return Edge{u.i,v.i,v.x-u.x,v.y-u.y}.norm();}
using Cell=vector<Pt>;
using Region=vector<Cell>;
struct Work:Test{
    Edge E[45];
    M um=0;
    #include "octtight.h"
    int match(Edge b){
       for(int k=0;k<n;k++)if(E[k]==b)return k;
       return -1;
    }
    bool can(Edge e,bool spoke=false){
        if(e.a==e.b)return false;
        int ct=0,ma=spoke;
        for(int k=0;k<n;k++)if(e.a==E[k].a&&e.b==E[k].b){
           if(e==E[k])return false;
           ct++;ma+=bool(um&bit(k));
        }
        return ct<2||ct==2&&!ma;
    }
    int push(Edge b){
        assert(n<44&&b.a<b.b);
        E[n]=b;fill_n(row[n],7,0);
        if(b.a)row[n][b.a-1]=-1;
        row[n][b.b-1]=1;
        row[n][5]=b.x;row[n][6]=b.y;return n++;
    }
    bool blocks(){
        if(pc(um)>16)return false;
        int g=0,h=0,s=0,deg[6]={};
        FOR(a,um)FOR(b,a&(a-1)){
           auto e=E[lo(a)],v=E[lo(b)];
           if(e.a==v.a&&e.b==v.b){
               int x=e.x-v.x,y=e.y-v.y;
               if(g*y!=h*x)return false;
               g=x;h=y;
               deg[e.a]++;deg[e.b]++;
               if(++s>3)return false;
           }
        }
        int t=0;for(int i:deg)if(i>1){if(i>2||t)return false;t++;}
        FOR(a,um){
           int k=lo(a);
           int ct=0;for(int i=0;i<n;i++)if(E[k].a==E[i].a&&E[k].b==E[i].b)ct++;
           if(ct>2)return false;
        }
        return true;
    }
    void cost(int &s,int e,int f,int g){
       assert(s<62&&min({e,f,g})>=0);
       extra[s]=bit(e)|bit(f);Q[s]=extra[s]|bit(g);
       assert(pc(Q[s])==3);s++;
    }
    bool dualtest(int s,int it=42){
       return dual(bit(s)-1,bit(n)-1,um,0,it);
    }
    #include "apre.h"
    bool region(const Region& cells){
       int s=0,f=n;
       cnt[1]++;
       int q=interior+2;
       for(auto&a:cells){
          q+=a.size()-2;
          if(a.size()==3){
             int e[3];for(int i=0;i<3;i++)e[i]=match(edge(a[i],a[(i+1)%3]));
             for(int i=0;i<3;i++)cost(s,e[i],e[(i+1)%3],e[(i+2)%3]);
          }
       }
       assert(q==12);
       if(!blocks()||dualtest(s,100))return true;
       cnt[2]++;
       bool result=search(cells,s);
       n=f;um=bit(n)-1;
       if(!result){
           if(cnt[14]++<10){
              cerr<<"open "<<code<<" "<<n<<" cost "<<s<<" ";
              for(int j=0;j<n;j++)cerr<<string(E[j])<<" ";
              cerr<<best<<endl;
           }
       }
       return result;
    }
    bool split(const Region&cells,Edge lower){
       if(n>=wallLow&&!region(cells))return false;
       if(n==wallHigh)return true;
       int more=0;
       for(int j=1;j<cells.size();j++)more+=cells[j].size()-3;
       if(n+more<wallLow)return true;
       for(int j=1;j<cells.size();j++){
          auto &a=cells[j];int g=a.size();
          for(int u=0;u<g;u++)for(int v=u+2;v<g-(u==0);v++){
             auto e=edge(a[u],a[v]);if(e<=lower||!can(e,true))continue;
             push(e);um=bit(n)-1;
             if(blocks()){
                Region next=cells;
                next[j].erase(next[j].begin()+u+1,next[j].begin()+v);
                next.emplace_back(a.begin()+u,a.begin()+v+1);
                if(!split(next,e))return false;
             }
             n--;um=bit(n)-1;
          }
       }
       return true;
    }
    bool read(){
       int c[15],x[15],y[15],p[15];if(!(cin>>cut>>c[0]))return false;
       for(int i=1;i<N;i++)assert(cin>>c[i]);
       for(int i=0;i<N;i++)assert(cin>>x[i]);
       for(int i=0;i<N;i++)assert(cin>>y[i]);
       for(int i=0;i<N;i++)assert(cin>>p[i]);
       auto next=[&](int i){return i==cut-1?0:i==N-1?cut:i+1;};
       auto prev=[&](int i){return i==0?cut-1:i==cut?N-1:i-1;};
       auto inc=[&](int i){return i==cut-1?wrap:i==N-1?-wrap:0;};
       auto at=[&](int i){return Pt{c[i],x[i],y[i]};};
       Region cells(1);
       for(int i=0;i<N;i++){
          cells.front().push_back(at(i));
          Pt w=at(next(i));w.x+=inc(i);auto b=edge(at(i),w);
          if(match(b)==-1)push(b);
       }
       um=bit(n)-1;
       M done=0;
       for(int i=0;i<N;i++)if(!(done&bit(i))){
          int a=i,u=0,v=0;Cell f;
          do{
             assert(!(done&bit(a)));done|=bit(a);
             f.push_back({c[a],x[a]+u,y[a]+v});
             u+=x[a]-x[p[a]];v+=y[a]-y[p[a]];
             a=prev(p[a]);u-=inc(a);
          }while(a!=i);
          assert(u==0&&v==0&&f.size()>=2);
          if(f.size()>2)cells.push_back(f);
       }
       assert(int(cells.size())==n-6+interior+1);
       for(int i=6-interior;i<6;i++)cells[0].push_back({i,0,0}); region0=move(cells);
       return true;
    }
    Region region0;
    void run(){
       cnt[0]++;
       if(n<=wallHigh&&blocks())split(region0,{-1,0,0,0});
    }
};
int main(int argc,char**argv){
   wrap=atoi(argv[1]);argv++;argc--;interior=atoi(argv[1]);argv++;argc--;N=atoi(argv[1]);assert(N>=6&&N<=12&&0<=interior&&interior<=2&&N+interior>=6);
   wallLow=atoi(argv[2]);wallHigh=atoi(argv[3]);
   int l=argc>4?atoi(argv[4]):1,r=argc>5?atoi(argv[5]):100000;
   assert(9<=wallLow&&wallLow<=wallHigh&&wallHigh<=18-N-3*interior);
   for(code=1;code<=r;code++){
       Work h;if(!h.read())break;
       if(code<l)continue;
       h.run();
       cout<<code;
       for(int j=0;j<18;j++)cout<<" "<<cnt[j];
       cout<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
   }
   cerr<<"Total failures "<<cnt[14]<<endl;

}

