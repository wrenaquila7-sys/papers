LL visited=0,complete=0,full=0;
struct Selection{
 Core &g;
 vector<int> fi[4096],si[96],ei[288];
 vector<int> face,block,edge;
 int u[4096]{},freef[4096]{},r[96]{},frees[96]{},d[288]{},freee[288]{};
 vector<int> mark,stack;
 Selection(Core&c):g(c),mark(c.t.size(),0){
   for(int i=0;i<(int)g.t.size();i++){
      auto &x=g.t[i];if(!x.live)continue;
      for(int y:x.f){if(!freef[y]++)face.push_back(y);fi[y].push_back(i);}
      for(int y:x.e){if(!freee[y]++)edge.push_back(y);ei[y].push_back(i);}
      int y=x.s;
      if(!frees[y]++)block.push_back(y);
      si[y].push_back(i);
      if(x.b){
         if(!frees[x.b]++)block.push_back(x.b);
         si[x.b].push_back(i);
      }
   }
 }
 void set(int i,int h){
    assert(!mark[i]&&h);
    stack.push_back(i);
    mark[i]=h;
    int b=h>0;
    auto &x=g.t[i];
    for(int f:x.f)freef[f]--,u[f]+=b;
    for(int e:x.e)freee[e]--,d[e]+=b;
    frees[x.s]--;r[x.s]+=b;
    if(x.b)frees[x.b]--,r[x.b]+=b;
 }
 void rollback(int n){
    while(stack.size()>n){
       int i=stack.back();stack.pop_back();
       int b=mark[i]>0;mark[i]=0;
       auto&x=g.t[i];
       for(int f:x.f)freef[f]++,u[f]-=b;
       for(int e:x.e)freee[e]++,d[e]-=b;
       frees[x.s]++;r[x.s]-=b;
       if(x.b)frees[x.b]++,r[x.b]-=b;
    }
 }
 void force(vector<int>&v,int h){for(int i:v)if(!mark[i])set(i,h);}
 void go(){
    visited++;
    if(!(visited%100000))cout<<"branch "<<visited<<" "<<full<<" "<<total<<" "<<ok<<" "<<(double)clock()/CLOCKS_PER_SEC<<endl;
    int best;
    do{
       int n=stack.size(),cost=10000;
       best=-1;
       for(int f:face){
          if(u[f]>2||(u[f]==1&&!freef[f]))return;
          if(!freef[f])continue;
          if(u[f]==2||u[f]+freef[f]==1)force(fi[f],-1);
          else if(u[f]==1&&freef[f]==1)force(fi[f],1);
          else if(u[f]==1&&freef[f]<cost){
             cost=freef[f];for(int i:fi[f])if(!mark[i])best=i;
          }
       }
       for(int s:block){
          if(g.r[s]<0){
             if(r[s]>2)return;
             if(r[s]==2&&frees[s])force(si[s],-1);
             continue;
          }
          int q=g.r[s]-r[s];
          if(q<0||q>frees[s])return;
          if(!frees[s])continue;
          if(!q||q==frees[s])force(si[s],q?1:-1);
          else if(frees[s]<cost){
             cost=frees[s];for(int i:si[s])if(!mark[i])best=i;
          }
       }
       for(int e:edge){
          if(d[e]+freee[e]<3)return;
          if(freee[e]&&d[e]+freee[e]==3)force(ei[e],1);
       }
       if(stack.size()==n)break;
    }while(true);
    if(best<0){
       full++;
       Lift q;q.setup();q.degree=d;
       for(int f:face)if(u[f])q.faceeq(f);
       q.solve();
       if(full<=2){
          cout<<"full "<<T<<" ";
          for(int j=1;j<6;j++)for(int i=0;i<j;i++)cout<<E[i][j].a<<E[i][j].s<<" ";
          cout<<endl;
       }
       return;
    }
    int n=stack.size();
    set(best,1);go();rollback(n);
    set(best,-1);go();rollback(n);
 }
};
