
#include "support.h"
#include "qcone.h"
long long cnt[50]={};
int target=7;
struct Work:Test{
    Edge E[45];M um=0;
    int size[6],ord[6];
    int mat[6][6]={},dist[6][6]={},wall[6][6]={};
    int get(Edge e){
       e=e.norm();M m0=adj[e.a][e.b];
       FOR(t,m0)if(E[lo(t)]==e)return lo(t);
       return -1;
    }
    int insert(Edge e,bool mark){
       if(e.a==e.b)return -1;
       e=e.norm();
       int a=e.a,b=e.b;
       M block=adj[a][b];
       FOR(t,block){
          auto x=E[lo(t)];
          int i=e.x-x.x,j=e.y-x.y;
          if(abs(i)>1||abs(j)>1||i*j<0)return -1;
          if(!i&&!j){
             if(!mark)return lo(t);
             if((t&-t)&um||pc(block)==3)return -1;
             if(!doubleOK(t&-t,a,b,i,j))return -1;
             um|=t&-t;return lo(t);
          }
       }
       if(pc(block)>=(mark||(um&block)?2:3))return -1;
       if(mark&&!doubleOK(0,a,b,e.x,e.y))return -1;
       assert(n<45);E[n]=e;
       fill_n(row[n],7,0);
       if(a)row[n][a-1]=-1;
       row[n][b-1]=1;row[n][5]=e.x;row[n][6]=e.y;
       if(mark)um|=bit(n);
       adj[a][b]|=bit(n);return n++;
    }
    bool doubleOK(M exist,int a,int b,int x,int y){
       M g=adj[a][b]&um;
       if(!g)return true;
       int k=lo(g);
       if(exist)x=E[lo(exist)].x,y=E[lo(exist)].y;
       int i=x-E[k].x,j=y-E[k].y;
       if(j||abs(i)!=1)return false; // require all two-spoke differences parallel to X
       int d=0,degs[6]={};
       for(int l=0;l<6;l++)for(int r=l+1;r<6;r++)if((l==a&&r==b)||pc(adj[l][r]&um)>=2){
          if(++d>3)return false;degs[l]++;degs[r]++;
       }
       int t=0;for(auto v:degs)if(v>1){if(v>2||t)return false;t++;}
       return true;
    }
    void pop(int k,M u){
        while(n>k){auto e=E[--n];adj[e.a][e.b]^=bit(n);}
        um=u;
    }
    void tri(int s,int u,int v,int e){
        extra[s]=bit(u)|bit(v);Q[s]=extra[s]|bit(e);
        assert(pc(Q[s])==3);
    }
    vector<pair<int,int>> L[6][6];
    void setup(M mask){
       int s=0;
       for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
          int d=100;
          if(mask&bit(6*i+j)){
             d=1;int r=insert({i,j,0,0},true);assert(r>=0);
             wall[i][j]=wall[j][i]=1;
             mat[i][j]=mat[j][i]=r;
          }
          dist[i][j]=dist[j][i]=d;
       }
       assert(n==9);
       for(int k=0;k<6;k++)for(int i=0;i<6;i++)for(int j=0;j<6;j++)dist[i][j]=min(dist[i][j],dist[i][k]+dist[k][j]);
       for(int i=0;i<6;i++)for(int j=0;j<6;j++)for(int k=j+1;k<6;k++)if(wall[i][j]&&wall[i][k]&&wall[j][k])
          tri(s++,mat[i][j],mat[i][k],mat[j][k]);
       assert(s==12);
       for(int k=0;k<9;k++){fans[E[k].a]|=bit(k);fans[E[k].b]|=bit(k);}
       for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(j!=i){
          int r=dist[i][j]==3?2:1;
          for(int x=-r;x<=r;x++)for(int y=-r;y<=r;y++){
             if(wall[i][j]&&(y||abs(x)!=1))continue;
             L[i][j].push_back({x,y});
          }
       }
    }
    #include "torders.h"
    bool check(int s){
       return early()&&(!placed||!dual(bit(s)-1,bit(n)-1,um,0,26));
    }
    void walk(int d,int s,int left,int a,int x,int y,int t){
       int i=ord[d],b=(i+5)%6,old=n;M save=um;
       if(!left){
          int k=insert({a,b,-x,-y},false);
          if(k>=0){
             cnt[3]++;
             tri(s,t,mat[i][b],k);
             ready|=3<<(2*i);
             if(check(s+1)){
                cnt[4]++;
                if(d==5){cnt[6]++;assert(false);}
                else begin(d+1,s+1);
             }
          }
          ready&=~(3<<(2*i));
          pop(old,save);return;
       }
       bool first=true;
       for(int l=9;l<n;l++)if(E[l].x||E[l].y)first=false;
       for(int j=0;j<6;j++)if(j!=i&&j!=a&&(left>1||j!=b)){
          for(auto [u,v]:L[i][j]){
             if(first&&(u<0||u==0&&v<0))continue;
             ray[placed]={i,j,u,v};
             if(!surrounds(placed+1))continue;
             int f=insert({i,j,u,v},true);
             if(f<0)continue;
             int g=insert({a,j,u-x,v-y},false);
             if(g>=0){
                tri(s,t,f,g);
                cnt[2]++;
                fans[i]|=bit(f);placed++;
                if(left==1||check(s+1))walk(d,s+1,left-1,j,u,v,f);
                placed--;fans[i]^=bit(f);
             }
             pop(old,save);
          }
       }
    }
    void begin(int d,int s){
       int i=ord[d],a=(i+1)%6;
       walk(d,s,size[i],a,0,0,mat[i][a]);
    }
    void organize(int i,int h){
       if(i==6){
          if(h)return;
          cnt[0]++;
          iota(ord,ord+6,0);
          sort(ord,ord+6,[&](int i,int j){return size[i]<size[j];});
          begin(0,12);
          if(cnt[0]%5==0)cerr<<"steps "<<cnt[0]<<" "<<cnt[2]<<" "<<cnt[4]<<" "<<cnt[6]<<" "<<cnt[7]<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
          return;
       }
       for(int j=wall[(i+1)%6][(i+5)%6];j<=h;j++){
          size[i]=j;organize(i+1,h-j);
       }
    }
};
M ed(int i,int j){if(i>j)swap(i,j);return bit(6*i+j);}
vector<M> tris(int a,int b){
   if(b==a+1)return {ed(a,b)};
   vector<M> z;
   for(int i=a+1;i<b;i++)for(auto p:tris(a,i))for(auto q:tris(i,b))z.push_back(p|q|ed(a,b));
   return z;
}
int main(int argc,char**argv){
  assert(argc==2);target=atoi(argv[1]);assert(3<=target&&target<=7);int l=0;
  for(auto m:tris(0,5)){
     M z=m;
     for(int r=0;r<6;r++)for(int s:{1,-1}){
        M u=0;FOR(t,m)u|=ed((6+r+s*(lo(t)/6))%6,(6+r+s*(lo(t)%6))%6);
        z=min(z,u);
     }
     if(z!=m)continue;
     l++;
     Work w;w.setup(m);w.organize(0,target);
     cout<<l<<" "<<m;for(int j=0;j<10;j++)cout<<" "<<cnt[j];
     cout<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
  }
   assert(l==3&&!cnt[6]);
}
