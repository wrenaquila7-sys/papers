
    static constexpr int maxD=640,BAD=-999;
    struct Arc{int j,t,id;};
    struct Fan{int root,dir=0;vector<int> ray,used;vector<array<int,3>> seam;};
    struct List{int id; vector<Fan> opt;};
    struct Place{
       int g,K;bool main,strip;int colors[12];int sidecode[12];
       int D[12][12][15];
       vector<Arc> rays[12];Arc start[12],end[12];
       int low,top,minCount;
       int side(int j){return !main?0:j>=N?2:j<K?0:1;}
       int stride(int j){return side(j)==0?K:N-K;}
       int anchor(int j){return side(j)==0?0:K;}
       int sign(int j){return side(j)==0?1:-1;}
       int get(int i,int j,int t){
           if(abs(t)>7)return BAD;
           return D[i][j][t+7];
       }
       int between(Arc a,Arc b){return get(a.j,b.j,b.t-a.t);}
       void attach(int i,int j,int t,int id){
           assert(get(i,j,t)==BAD);
           D[i][j][7+t]=D[j][i][7-t]=id;
           rays[i].push_back({j,t,id});rays[j].push_back({i,-t,id});
       }
       int rank(int i,Arc a){
           if(side(a.j)==2)return 0;
           if(side(i)==2)return (side(a.j)==0?-500:500)+a.j+sign(a.j)*a.t*stride(a.j);
           if(side(i)!=side(a.j))return a.j+sign(a.j)*a.t*stride(a.j);
           int u=a.j-i+sign(i)*a.t*stride(i);
           return (u<0?1000:-1000)+u;
       }
    };
    vector<Place> pieces;
    vector<List> fans;
    Edge cand[maxD];
    bool spoke[maxD];int where[maxD];
    int countD,wallnum;
    using Bits=bitset<maxD>;
    Bits live;
    #include "anchor.h"
    int label(int b){return b<0?~b:where[b];}
    bool addOne(int b,bool mark){
        if(b<0)return true;
        if(where[b]<0){
           if(!can(cand[b],mark))return false;
           where[b]=push(cand[b]);
        }
        if(mark){
            if(um&bit(where[b]))return false;
            um|=bit(where[b]);
        }
        return true;
    }
    void init(const Cell& a,bool main,int s){
       pieces.emplace_back();auto &p=pieces.back();
       int g=p.g=a.size();for(int i=0;i<g;i++)p.colors[i]=a[i].i;p.main=main;p.strip=main&&wrap;p.K=main?cut:g;
       p.minCount=main?2*(N+3*interior):2*(g-3);
       for(auto &r:p.D)for(auto &u:r)fill_n(u,15,BAD);
       for(int i=0;i<g;i++)if(p.side(i)!=2){
          int j=i+1,t=0;
          if(j==p.anchor(i)+p.stride(i)){j=p.anchor(i);if(p.strip)t=p.sign(i);}
          Pt v=a[j];v.x+=t;
          int b=match(edge(a[i],v));assert(b>=0);
          // A detached wall in a bounded annulus is incident twice.
          if(p.get(i,j,t)==BAD)p.attach(i,j,t,~b);
          else assert(p.get(i,j,t)==~b);
          p.start[i]={j,t,~b};p.end[j]={i,-t,~b};
       }
       p.low=countD;
       for(int i=0;i<g;i++)for(int j=i+1;j<g;j++)if(a[i].i!=a[j].i){
          int w=p.strip?7:0;
          for(int d=-w;d<=w;d++){
             if(p.side(i)==p.side(j)&&abs(j-i+p.sign(i)*d*p.stride(i))>=p.stride(i))continue;
             if(p.get(i,j,d)!=BAD)continue;
             Pt v=a[j];v.x+=d;Edge e=edge(a[i],v);
             if(!can(e)||!offer(e,false))continue;
             push(e);
             bool no=dualtest(s,38);n--;
             if(no)continue;
             assert(countD<maxD);
             p.attach(i,j,d,countD);cand[countD++]=e;
          }
       }
       p.top=countD;
    }
    bool support(Place &p){
       int c=p.top-p.low;
       if(c<p.minCount)return false;
       for(;;){
          int k=0;
          for(int i=0;i<p.g;i++)for(auto a:p.rays[i])if(a.j>i&&a.id>=0&&live[a.id]){
              bool ok=false;
              for(auto x:p.rays[i]){
                 if(x.id>=0&&!live[x.id])continue;
                 int u=p.between(a,x);if(u==BAD||(u>=0&&!live[u]))continue;
                 for(auto y:p.rays[i]){
                    if(y.j<=x.j||(y.id>=0&&!live[y.id]))continue;
                    int w=p.between(x,y);if(w<0||!live[w])continue;
                    int v=p.between(a,y);if(v==BAD||(v>=0&&!live[v]))continue;
                    ok=true;break;
                 }
                 if(ok)break;
              }
              if(!ok)live.reset(a.id);else k++;
          }
          if(k<p.minCount)return false;
          if(k==c)return true;
          c=k;
       }
    }
    bool getFans(Place&p,int i){
       fans.push_back({i,{}});
       auto &opt=fans.back().opt;
       vector<Arc> options;
       for(auto a:p.rays[i])if(a.id>=0&&live[a.id]&&offer(cand[a.id],true))options.push_back(a);
       bool full=p.side(i)==2;
       // For the bounded annulus and the interior rays we can simply allow all orders.
       bool ordered=!p.main||p.strip;
       vector<Arc> path;
       auto rec=[&](auto&&rec,int last,int num)->void{
           Arc u=path.back(),v=full?path[0]:p.end[i];
           if((!full||num>=3)&&p.between(u,v)!=BAD){
              Fan f;f.root=p.colors[i];
              for(auto x:path)if(x.id>=0){
                 f.ray.push_back(x.id);
                 if(p.strip){
                    int a=p.side(i)==1,b=p.side(x.j)==1;
                    if(a!=b)f.dir|=a?1:2;
                 }
              }
              bool ok=true;
              for(int j=0;j<path.size();j++){
                  auto a=path[j],b=j+1==path.size()?v:path[j+1];
                  int c=p.between(a,b);
                  if(c>=0&&!live[c]){ok=false;break;}
                  if(c>=0)f.used.push_back(c);
                  f.seam.push_back({a.id,b.id,c});
              }
              if(ok)opt.push_back(move(f));
           }
           if(num+wallnum>=16-(interior&&!full?3:0))return;
           for(Arc a:options){
              bool active=p.side(a.j)!=2;
              int key=p.rank(i,a);
              if(active&&ordered&&key<=last)continue;
              int b=p.between(u,a);if(b==BAD||(b>=0&&!live[b]))continue;
              bool clash=false;
              for(auto c:path)if(c.id==a.id)clash=true;
              if(clash)continue;
              path.push_back(a);rec(rec,active?key:last,num+1);path.pop_back();
           }
       };
       if(full){
           for(auto a:options){
              path={a};rec(rec,p.rank(i,a),1);
           }
       }else{
           path={p.start[i]};rec(rec,-5000,0);
       }
       return !opt.empty();
    }
    bool spare(){
       for(auto &p:pieces){
           int c=0;
           for(int t=p.low;t<p.top;t++)if(live[t]&&(where[t]>=0||(can(cand[t])&&offer(cand[t],false))))c++;
           if(c<p.minCount)return false;
       }
       return true;
    }
    #include "across.h"
    int minrays[30]={};
    bool alone(Fan &f,int s){
       bool ok=true;int old=n;M save=um;
       for(int b:f.ray)if(!addOne(b,true)){ok=false;break;}
       if(ok)for(int b:f.used)if(!addOne(b,false)){ok=false;break;}
       if(ok&&blocks()&&makeBounds()&&spare()){
          int r=s;for(auto [i,j,k]:f.seam)cost(r,label(i),label(j),label(k));
          ok=!dualtest(r,48);
       }else ok=false;
       for(int b:f.ray)if(where[b]>=old)where[b]=-1;
       for(int b:f.used)if(where[b]>=old)where[b]=-1;
       n=old;um=save;
       return ok;
    }
    bool prepare(int s){
       fill_n(where,countD,-1);
       for(auto &v:fans){
           auto &a=v.opt;
           erase_if(a,[&](Fan &f){return !alone(f,s);});
           if(a.empty())return false;
           stable_sort(a.begin(),a.end(),[](auto&u,auto&v){return u.ray.size()<v.ray.size();});
       }
       sort(fans.begin(),fans.end(),[](auto&a,auto&b){return a.opt.size()<b.opt.size();});
       assert(fans.size()<30);minrays[fans.size()]=0;
       for(int j=int(fans.size())-1;j>=0;j--)minrays[j]=minrays[j+1]+fans[j].opt[0].ray.size();
       return true;
    }
    bool pick(int d,int s,int dir=0){
       if(d==fans.size()){
           if(wrap&&dir!=3)return true;
           assert(s==pc(um)+wallnum);
           cnt[8]++;
           if(wallnum==9&&s<21)return true;
           if(checkAll(s)||complete(s,0))return true;
           cnt[9]++;
           cerr<<"u "<<pc(um)<<" n "<<n<<" s "<<s<<" best "<<best<<endl;
           for(int k=0;k<n;k++)cerr<<string(E[k])<<((um>>k&1)?"* ":"  ");cerr<<endl;
           return false;
       }
       for(auto&f:fans[d].opt){
          if(f.ray.size()+pc(um)+minrays[d+1]>16)break;
          int old=n;M save=um;
          if(++cnt[6]%500000==0)cerr<<"vis "<<cnt[6]<<" "<<cnt[7]<<" "<<cnt[8]<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
          bool ok=true;
          for(int b:f.ray)if(!addOne(b,true)){ok=false;break;}
          if(ok)for(int b:f.ray)tail[where[b]]=f.root;
          if(ok)for(int b:f.used)if(!addOne(b,false)){ok=false;break;}
          if(ok&&blocks()&&makeBounds()&&spare()){
             int r=s;
             for(auto [i,j,k]:f.seam)cost(r,label(i),label(j),label(k));
             if(!dualtest(r,42)){
                 cnt[7]++;
                 if(!pick(d+1,r,dir|f.dir))return false;
             }
          }
          for(int b:f.ray)if(where[b]>=old)where[b]=-1;
          for(int b:f.used)if(where[b]>=old)where[b]=-1;
          n=old;um=save;
       }
       return true;
    }
    bool search(const Region& cells,int s){
       if(wrap){
           anchor=-1;
           for(int i=0;i<cut;i++)for(int j=cut;j<N;j++)if(cells[0][i].i==cells[0][j].i&&cells[0][i].x==cells[0][j].x)anchor=cells[0][i].i;
           assert(anchor>=0);
       }
       if(!makeBounds())return true;countD=0;wallnum=n;pieces.clear();fans.clear();live.set();
       for(auto &c:cells)if(c.size()>3){
           init(c,&c==&cells[0],s);
           if(!support(pieces.back()))return true;
       }
       cnt[3]++;
       for(auto&p:pieces)for(int i=0;i<p.g;i++)if(!getFans(p,i))return true;
       if(!prepare(s))return true;cnt[4]++;
       cerr<<"test "<<code<<" f "<<n<<" m "<<countD<<" l "<<live.count()+countD-maxD<<" opts";for(auto &r:fans)cerr<<" "<<r.opt.size();cerr<<endl;
       fill_n(where,countD,-1);
       return pick(0,s);
    }

