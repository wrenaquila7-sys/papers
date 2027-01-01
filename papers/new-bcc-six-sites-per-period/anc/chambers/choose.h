#include "bc.h"
long long counters[24];
struct Link:Work{
 int colors=0;
 M members[6]={},near[64]={};
 M edge3=0,edges=0;
 int fNo[64][4]={};
 Code code;
 void start(Desc &b){
    basics(b);
    colors=b.n;edges=bit(n)-1;
    for(int i=0;i<q;i++){
       FOR(t,mask[i])members[lo(t)]|=bit(i);
       int k=0;
       for(int j=0;j<m;j++)if(faces[j]&bit(i)){
          near[i]|=faces[j];assert(k<4);fNo[i][k++]=j;
       }
       assert(k==4);
    }
    for(int i=0;i<colors;i++)for(int j=i+1;j<colors;j++)if(pc(adj[i][j])==3)edge3|=adj[i][j];
 }
 M connect(M s){
    M a=s&-s,h=a;
    while(h){
       M z=near[lo(h)]&s&~a;
       a|=z;h=(h&(h-1))|z;
    }
    return a;
 }
 int phase[64]={},nv=0,dir=0,rank=0;
 static int pack(int x,int y){return x+32768*y;}
 static int H(int x){return ((x+16384)&32767)-16384;}
 static int V(int x){return (x-H(x))/32768;}
 int place(int i,int c){
    int a=col[i][c];
    return phase[i]+pack(X(a),Y(a));
 }
 bool large(M s){
    M a=s&-s,h=a;
    phase[lo(a)]=0;
    rank=0;dir=0;
    while(h){
       int i=lo(h);h^=bit(i);
       FOR(t,near[i]&s){
          int j=lo(t);
          int x=this->a[lo(Q[i]&Q[j])].a;
          int d=place(i,x)-place(j,x);
          if(a&bit(j)){
             if(d!=0&&rank<2){
                if(!dir)rank=1,dir=d;
                else if(H(dir)*V(d)!=H(d)*V(dir))rank=2;
                else dir=gcd(dir,d);
             }
          }else{
             a|=bit(j);h|=bit(j);
             phase[j]+=d;
          }
       }
    }
    if(a!=s)return false;
    nv=0;
    if(rank==2)return true;
    for(int c=0;c<colors;c++){
       int r[64],l=0;
       FOR(t,members[c]&s){
          int d=place(lo(t),c),x=H(d),y=V(d);
          if(dir){
             int u=H(dir),v=V(dir);
             if(v!=0){
                int k=(y-(y%abs(v)+abs(v))%abs(v))/v;
                x-=k*u;y-=k*v;
             }else x=(x%abs(u)+abs(u))%abs(u);
          }
          assert(abs(x)<16000);
          int w=pack(x,y);
          if(std::find(r,r+l,w)==r+l)r[l++]=w;
       }
       nv+=l;
    }
    return nv>=(rank?6:8);
 }
 M kernel(M u){
    M row[64]={};
    for(int i=0;i<m;i++){
       M p=faces[i]&u;
       while(p&&row[lo(p)])p^=row[lo(p)];
       if(p)row[lo(p)]=p;
    }
    M ans=0;
    for(int i=q-1;i>=0;i--)if(u&bit(i)){
       if(!row[i])ans|=bit(i);
       else{
          M r=row[i]^bit(i);
          FOR(t,r)if(row[lo(t)])r^=row[lo(t)];
          if(r)ans|=bit(i);
          row[i]=bit(i)|r;
       }
    }
    return ans;
 }
};
struct Choose:Link{
 long long cnt=0;int out=0;
 virtual void report(M s){
    cout<<"hit "<<n<<" "<<q<<" "<<rank<<" "<<nv<<" "<<s<<" "<<odd;
    for(auto t:code)cout<<" "<<t;cout<<"\n";
 }
 bool possible(M s,M u){
    M r=0,t=0,again=0;
    FOR(t0,s){
        int k=lo(t0);r|=Q[k];
        for(int j:fNo[k]){
           int l=pc(s&faces[j]),d=pc(s&faces[j]&u);
           if(2*l-d>6)return false;
        }
    }
    return true;
 }
 void select(M s,M opt,M left,int depth=0){
    counters[1]++;
    M pick=0;
    while(left){
       pick=~M(0);
       FOR(t,left){
          M now=by[lo(t)]&opt;
          if(!now)return;
          if(pc(now)<pc(pick))pick=now;
          if(pc(pick)==1)break;
       }
       if(pc(pick)>1)break;
       s|=pick;opt^=pick;left&=~Q[lo(pick)];
    }
    M all=s|opt;
    if(pc(all)<5)return;
    if(connect(all)!=all){
       M part=connect(all);
       if((s&part)&&((~part)&s))return;
       if(s&part)opt&=part;
       else if(s)opt&=~part;
       else {select(0,part,left);select(0,all^part,left);return;}
       if(all!=(s|opt)){select(s,opt,left);return;}
    }
    if(!left&&s==all&&!large(s))return;
    if(pc(s)>=4){
       odd=trace&all;
       if(odd)odd=kernel(all);
       if(!possible(s,odd))return;
       counters[2]++;
       if(dual(s,E,0,0,depth?12:26))return;
    }
    if(left){
       FOR(t,pick){
          M b=t&-t;
          opt^=b;
          select(s|b,opt,left&~Q[lo(t)],depth+1);
       }
       return;
    }
    if(opt){
       M p=opt&-opt;
       select(s,opt^p,0,depth+1);
       select(s|p,opt^p,0,depth+1);
       return;
    }
    assert(s==all);
    counters[3+rank]++;
    if(odd)counters[6+rank]++;
    report(s);
 }
 void work(Code c){
   Desc b;b.decode(c);code=c;start(b);counters[0]++;
   if(q<5)return;
   select(0,qa,edges);
 }
};

