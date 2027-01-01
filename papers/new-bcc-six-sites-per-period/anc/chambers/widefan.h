int maxd; void prep(){maxd=7;}
struct Fan{
   M rays;
   int ix[7];OrderMask fit;
};
struct Orient:Link{
    int base(Edge e){
       if(e.a==e.b)return -1;
       e=e.norm();
       int i=e.a,j=e.b,num=0;
       for(int k=0;k<n;k++)if(edge[k].a==i&&edge[k].b==j){
           Edge old=edge[k];if(old==e)return k;
           if(++num>=(du[i][j]<0?3:2))return -1;
           int x=e.x-old.x,y=e.y-old.y;
           if(abs(y)>1||(!y&&abs(x)>1))return -1;
           for(int l=marks;l<n;l++)for(int p=0;p<l;p++){
               auto f=edge[l],d=edge[p];if(f.a!=d.a||f.b!=d.b)continue;
               if(abs(x*(f.y-d.y)-y*(f.x-d.x))>1)return -1;
           }
       }
       int g=n;assert(n<40);
       push(i,j,e.x,e.y);
       return g;
    }

    vector<Fan> opt[6];
    M inc[6]={};
    int role[6]={};
    bool ok[18][18];
    bool live=false;
    M picked[6];
    #include "sign.h"
    static constexpr int ycap=483,ytop=607,xcap=597,xtop=893;
    #include "extent.h"
    bool valid(Edge a){
       int k=base(a);
       if(k<marks)return k>=0;
       bool good=!dual(0,bit(n)-1,bit(marks)-1,0,26);
       n=marks;return good;
    }
    bool makeFan(int i,const int *p,int f,int s){
       for(int j=0;j<f;j++){
          int u=p[j],v=p[(j+1)%f];
          auto l=edge[u].from(i),r=edge[v].from(i);
          int b=base(Edge{l.b,r.b,r.x-l.x,r.y-l.y});
          if(b<0)return false;
          Q[s+j]=bit(b)|bit(u)|bit(v);extra[s+j]=bit(u)|bit(v);
       }
       return true;
    }
    bool list(int i){
       M incident=inc[i];auto &a=opt[i];
       for(M sub=incident;sub;sub=(sub-1)&incident){
          int f=pc(sub);if(f<3||f>maxd)continue;
          Fan b{sub,{}};int c=0;FOR(x,sub)b.ix[c++]=lo(x);
          OrderMask a1,a2;FOR(x,sub)a1|=up[i][lo(x)],a2|=down[i][lo(x)];
          b.fit=a1&a2;if(b.fit.none())continue;
          int *p=b.ix;
          do{
             if(p[1]>p[f-1])continue;
             bool yes=true;
             for(int j=0;j<f;j++)if(!ok[p[j]][p[(j+1)%f]]){yes=false;break;}
             if(!yes)continue;
             n=marks;
             if(!makeFan(i,p,f,0))continue;
             cnt[4]++;
             if(dual(bit(f)-1,bit(n)-1,bit(marks)-1,0,46))continue;
             a.push_back(b);cnt[5]++;
          }while(next_permutation(p+1,p+f));
       }
       n=marks;
       return !a.empty();
    }
    void dfs(int t,M done,M used,int w,int s,OrderMask allowed){
       if(t==6){
          if(w<wallCount||w>13)return;
          assert(s==marks+w&&pc(used)==marks);
          cnt[6]++;if(!signs())return;cnt[10]++;
          if(dual(bit(s)-1,bit(n)-1,bit(marks)-1,0,64))return;
          copy_n(picked,6,cone);
          bool reject=dual(bit(s)-1,bit(n)-1,bit(marks)-1,0,450);
          fill_n(cone,6,M(0));
          if(reject)return;
          cnt[7]++;live=true;
          if(cnt[7]<=16){
             for(int i=0;i<n;i++){auto e=edge[i];cerr<<e.a<<e.b<<"."<<e.x<<","<<e.y<<" ";}
             cerr<<best<<endl;
             for(int i=0;i<s;i++)cerr<<hex<<Q[i]<<":"<<extra[i]<<" ";cerr<<dec<<endl;
          }
          return;
       }
       int i=role[t],b=n;M need=(done&inc[i])&~used;
       for(auto &f:opt[i]){
          picked[i]=f.rays;int g=pc(f.rays);if((need&~f.rays)||s+g+3*(5-t)>marks+13)continue;
          int nw=w+pc(used&f.rays);if(nw>13)continue;
          OrderMask accepted=allowed&f.fit;if(accepted.none())continue;
          if(makeFan(i,f.ix,g,s)){
             if((t==1||t==3)&&dual(bit(s+g)-1,bit(n)-1,bit(marks)-1,0,30)){}
             else dfs(t+1,done|inc[i],used|f.rays,nw,s+g,accepted);
          }
          n=b;
       }
    }
    void run(){
       if((up[0][0]|down[0][0]|up[1][0]|down[1][0]|up[2][0]|down[2][0]|up[3][0]|down[3][0]|up[4][0]|down[4][0]|up[5][0]|down[5][0]).none())return;
       assert(maxd<=18);
       for(int j=0;j<marks;j++)inc[edge[j].a]|=bit(j),inc[edge[j].b]|=bit(j);
       copy_n(inc,6,picked);
       if(!signs())return;
       cnt[11]++;
       if(!extent(13))return;
       cnt[13]++;
       for(int i=0;i<6;i++){
          FOR(u,inc[i])FOR(v,u&(u-1)){
             int j=lo(u),k=lo(v);
             auto l=edge[j].from(i),r=edge[k].from(i);
             ok[j][k]=ok[k][j]=valid(Edge{l.b,r.b,r.x-l.x,r.y-l.y});
          }
          if(!list(i))return;
          role[i]=i;
       }
       sort(role,role+6,[&](int i,int j){return opt[i].size()<opt[j].size();});
       cnt[9]++;dfs(0,0,0,0,0,~OrderMask{});
       if(live)cnt[8]++;
    }
};
