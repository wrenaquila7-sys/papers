I64 fillcnt[32],ffail;
vector<int> diffs;
using Key=uint64_t;
struct Simplex{
 unsigned used=0;
 V x[6]={};
 bool has(int j)const{return used>>j&1;}
 void add(int j,int y){used|=1<<j;x[j]=y;}
 Key key()const{
    unsigned m=used;
    V a=x[__builtin_ctz(m)];
    Key h=used;
    for(m&=m-1;m;m&=m-1){
       int d=x[__builtin_ctz(m)]-a;
       assert(abs(d)<131072);
       h=(h<<18)+131072+d;
    }
    return h;
 }
 Key face(int i)const{
    auto t=*this;t.used^=1<<i;return t.key();
 }
};
struct Fill {
 int level=-1;
 const int *idx;
 Shape H[6][6];
 struct Face {Simplex c;int n=0;Key source;};
 Face f[320];
 int nf=0;
 unordered_map<Key,int> fi;
 Simplex tet[72];
 int nt=0,nstart=0;
 int sum=0;
 int incident[6]={};
 bool valid_edge(int i,int j,V d){
    if(i>j)swap(i,j),d=-d;
    if(level>=0&&j>=3&&(j<5||!(level&8))){
       int t=x(d)+(level>>(j-3)&1);
       if(i>=3){if(t!=(level>>(i-3)&1))return false;}
       else if(t<0||t>1)return false;
    }
    auto &h=H[i][j];
    if(h.contains(d))return true;
    if(j<=2)return false;
    return h.n<big&&abs(x(d))<=5&&abs(y(d))<=5&&abs(z(d))<=5&&addable(h,d);
 }
 void add_tet(Simplex t){
    Key h=t.key();
    for(int i=0;i<6;i++)if(t.has(i)){
        int &pos=fi[t.face(i)];
        if(!pos){
            pos=++nf;
            f[pos].c=t;f[pos].c.used^=1<<i;
            f[pos].source=h;f[pos].n=0;
        }
        ++f[pos].n;assert(f[pos].n<=2);
        for(int j=i+1;j<6;j++)if(t.has(j)){
           V d=t.x[j]-t.x[i];
           auto &q=H[i][j];if(!q.contains(d)){
              assert(q.n<big);q[q.n++]=d;sum++;incident[i]++;incident[j]++;
           }
        }
    }
    assert(nt<72);tet[nt++]=t;
 }
 bool can(const Simplex&t,int i){
   for(int j=0;j<6;j++)if(t.has(j)&&j!=i){
       auto it=fi.find(t.face(j));
       if(it!=fi.end()&&f[it->second].n==2)return false;
   }
   return true;
 }
 void pop(int before,const int (&old)[6][6]){
    auto &t=tet[--nt];
    for(int i=0;i<6;i++)if(t.has(i)){
       auto it=fi.find(t.face(i));
       if(--f[it->second].n==0)fi.erase(it);
       for(int j=i+1;j<6;j++)if(t.has(j)){
          if(H[i][j].n!=old[i][j]){H[i][j].n--;sum--;incident[i]--;incident[j]--;}
       }
    }
    nf=before;
 }
 bool length(int iters=18){
    Graph g;
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(H[i][j].n)g.add(i,j,H[i][j]);
    auto get=[&](const Simplex&t,int *e){
       int n=0;
       for(int i=0;i<6;i++)if(t.has(i))for(int j=i+1;j<6;j++)if(t.has(j)){
          int k=g.idx[i][j];
          auto &c=H[i][j];int h=find(c.begin(),c.end(),t.x[j]-t.x[i])-c.begin();
          assert(h<c.n);e[n++]=g.offset[k]+h;
       }
       return n;
    };
    int u[6];
    for(int i=0;i<nt;i++){
       assert(get(tet[i],u)==6);
       g.tet(u[0],u[1],u[2],u[3],u[4],u[5]);
    }
    for(int i=1;i<=nf;i++){
       assert(get(f[i].c,u)==3);
       g.face(u[0],u[1],u[2]);
    }
    if(g.bad(iters))return true;
#ifdef STRONG
    if(g.strong(30))return true;
    if(g.test.size()<=75)return Extended(g).extra(100);
    return false;
#else
    return false;
#endif
 }
 int branch(const Face &f,vector<Simplex>&out,int cap){
    int weight=0;
    auto &a=f.c;
    for(int k=0;k<6;k++)if(!a.has(k)){
       if(((a.used|(1<<k))&7)==7)continue;
       int first=__builtin_ctz(a.used),ref=-1;
       for(int i=0;i<6;i++)if(a.has(i)){
          if(H[min(i,k)][max(i,k)].n){ref=i;break;}
       }
       auto attempt=[&](V v){
          Simplex t=a;t.add(k,v);
          if(level>=0&&t.has(0))for(int h:{1,2})if(t.has(h)&&t.x[h]-t.x[0]==X)return;
          for(int i=0;i<6;i++)if(a.has(i)&&!valid_edge(i,k,v-a.x[i]))return;
          if(t.key()==f.source||!can(t,k))return;
          int r=0;
          for(int i=0;i<6;i++)if(a.has(i)){
             auto &q=H[min(i,k)][max(i,k)];
             if(!q.contains((i<k?1:-1)*(v-a.x[i]))) r++;
          }
          weight+=r==0?160:r==1?18:r==2?4:1;
          out.push_back(t);
       };
       if(ref!=-1){
          auto &q=H[min(ref,k)][max(ref,k)];
          int sign=k>ref?1:-1;
          for(V v:q)attempt(a.x[ref]+sign*v);
          if(q.n<big)for(int i:diffs){
             attempt(a.x[ref]+sign*(q[0]+i));
             if(weight>cap)return weight;
          }
       }else if(incident[k]==0){
          // Choose the new representative for the last absent site.
          attempt(a.x[first]);
       }else{
          for(int x=-5;x<=5;x++)for(int y=-5;y<=5;y++)for(int z=-5;z<=5;z++){
             attempt(a.x[first]+x+64*y+4096*z);
             if(weight>cap)return weight;
          }
       }
       if(weight>cap)return weight;
    }
    return weight;
 }
 void dfs(){
   fillcnt[0]++;
   if(fillcnt[0]%100000==0)cout<<"active "<<stats1[9]<<" "<<fillcnt[0]<<" "<<nt<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
   if(nt>15*big-6)return;
   int nf1=0;
   for(int p=1;p<=nf;p++)nf1+=f[p].n==1;
   if(nf1>4*(15*big-6-nt))return;
   if(!nf1){
      if(sum!=nt+6||nt<34)return;
      int cnt[6]={};
      for(int i=0;i<nt;i++)for(int j=0;j<6;j++)if(tet[i].has(j))cnt[j]++;
      for(int i=0;i<6;i++)if(cnt[i]!=2*incident[i]-4)return;
      fillcnt[6]++;
      if(length(80))return;
      cout<<"UNRESOLVED "<<nt<<" "<<sum<<endl;
      for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)cout<<i<<j<<" "<<H[i][j]<<endl;
      exit(4);
   }
   if(nt!=nstart&&length())return;
   vector<Simplex> options,test;
   int best=1000000;
   for(int p=1;p<=nf;p++)if(f[p].n==1){
      test.clear();
      int h=branch(f[p],test,best);
      if(!h)return;
      if(h<best){
         options.swap(test);best=h;
         if(h==1)break;
      }
   }
   fillcnt[1]++;
   fillcnt[2]+=options.size();
   fillcnt[3]++;
   int before=nf,old[6][6]={};
   for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)old[i][j]=H[i][j].n;
   for(auto &t:options){
       add_tet(t);
       dfs();
       pop(before,old);
   }
 }
 void run(){
    if(diffs.empty())for(int d=-MD+1;d<MD;d++)if(ok(d))diffs.push_back(d);
    nstart=nt;
    dfs();
    if(!(stats1[9]%100)){
       cout<<"fill "<<stats1[6]<<" "<<stats1[8]<<" "<<stats1[9]<<" ";
       for(int i=0;i<=6;i++)cout<<fillcnt[i]<<" ";
       cout<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
 }
};
