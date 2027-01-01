struct Extra {
 Graph &g;
 const Set**q;
 Shape (*z)[4];
 vector<int> possible[6][6];
 long long trials=0;
 bool maybe(int i,int j,int v){
    int e=g.idx[i][j];
    bool exists=g.a[e]==i&&g.b[e]==j;
    if(exists&&(g.edge[e].contains(v)||g.edge[e].n>=big||!addable(g.edge[e],v)))return false;
    trials++;
    int l=g.l,s=g.test.size();
    Shape save;
    int pre=g.m,uu=g.labels.size();
    // Temporarily append a displacement as a new block.
    Graph h=g;
    if(exists){
        int id=h.m-1;
        // redirection via a spare row in a separate copy, allowing a repeated block
    }
    h.add(i,j,{v});
    return !h.bad(20);
 }
 void run(){
    if(!q[3]->n){stats1[12]++;return;}
    auto out=stats1[9]<=5;
    int sum=0;
    for(int i=0;i<6;i++)for(int j=max(i+1,2);j<6;j++){
       auto &t=possible[i][j];
       int l=g.idx[i][j];
       if(!l){
          for(int a=-3;a<=3;a++)for(int b=-3;b<=3;b++)for(int c=-3;c<=3;c++){
             int v=a+64*b+4096*c;
             if(abs(a+b+c)>3)continue;
             bool ok=true;
             for(int x=0;x<big;x++)for(int y=0;y<x;y++)for(int t=0;t<y;t++)
                if(abs(det(U[x]-U[y],U[x]-U[t],v))>3)ok=false;
             if(ok&&maybe(i,j,v))t.push_back(v);
          }
       }else{
          auto &b=g.edge[l];
          for(int a=-MD+1;a<MD;a++)if(ok(a)&&maybe(i,j,b[0]+a))t.push_back(b[0]+a);
       }
       int k=l?g.edge[l].n:0;
       sum+=min(big,int(t.size())+k);
       if(out)cout<<"p "<<i<<j<<" "<<k<<"+"<<t.size()<<endl;
    }
    if(sum+big>=40)stats1[13]++;
    if(out)cout<<"sum "<<sum+big<<" "<<trials<<endl;
    if(!(stats1[9]%200))cout<<"ex "<<stats1[9]<<" "<<stats1[12]<<" "<<stats1[13]<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    if(stats1[9]==5000)exit(0);
 }
};
