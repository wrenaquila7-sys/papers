struct Associa{
  int tot=0;
  U usable,has[Q]={},unit[Q]={},state[64]={},pathv[64];
  vector<pair<int,U>> move[64];
  long long survivors=0;
  void init(){
     assert(N==7);
     U all=0;
     for(int i=0;i<quads.size();i++){
        int m=quads[i];
        unit[m]=1ULL<<i;
        all|=diags[m];
     }
     for(U t=all;t;t=(t-1)&all)if(popcount(t)==N-3){
        bool ok=true;
        for(int m:quads)if((t&diags[m])==diags[m])ok=false;
        if(!ok)continue;
        state[tot]=t|rim;
        for(int i=0;i<Q;i++)if(popcount(unsigned(i))==3&&!(allpairs[i]&~state[tot]))
           has[i]|=1ULL<<tot;
        tot++;
     }
     assert(tot==42);
     for(int i=0;i<tot;i++)for(int j=0;j<tot;j++)if(popcount(state[i]^state[j])==2)
        for(int m:quads)if((state[i]^state[j])==diags[m])
           move[i].emplace_back(j,unit[m]);
     for(int i=0;i<tot;i++)assert(move[i].size()==4);
  }
  bool pass(){
     U need=0,odd=0;
     for(int m:chosen){need|=unit[m];odd^=unit[m];}
     U avail=(1ULL<<tot)-1;
     for(int f=0;f<Q;f++)if(has[f]&&!count_f[f])avail&=~has[f];
     usable=0;
     while(avail){
        int i=countr_zero(avail);
        U span[64]={},seen=0,q=1ULL<<i,part=q;pathv[i]=0;
        avail^=q;
        while(q){
           int a=countr_zero(q);q&=q-1;
           for(auto [b,t]:move[a])if(need&t){
              U g=1ULL<<b;
              if(g&avail){
                 avail^=g;q|=g;part|=g;seen|=t;
                 pathv[b]=pathv[a]^t;
              }else if(g&part){
                 seen|=t;
                 U v=pathv[b]^pathv[a]^t;
                 while(v){
                    U&h=span[countr_zero(v)];
                    if(!h){h=v;break;}
                    v^=h;
                 }
              }
           }
        }
        if(seen!=need)continue;
        U v=odd;
        while(v&&span[countr_zero(v)])v^=span[countr_zero(v)];
        if(!v)usable|=part;
     }
     if(usable)survivors++;
     return usable!=0;
  }
} assoc;
