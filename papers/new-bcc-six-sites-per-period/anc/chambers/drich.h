vector<Table> patterns;
int wallCount,marks;
void build(int d,int b){
    patterns.clear();
    int p[6];iota(p,p+6,0);
    for(int shape=0;shape<2;shape++){
       if(shape&&d<2)continue;
       Table a={};
       auto connect=[&](int x,int y){a[x][y]=a[y][x]=1;};
       connect(0,1);
       if(d>=2)connect(shape?0:2,3);
       if(d>=3)connect(4,5);
       vector<pair<int,int>> left;
       for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(!a[i][j])left.push_back({i,j});
       set<Table> seen;
       for(int i=0;i<(1<<left.size());i++)if(popcount(unsigned(i))==b){
          auto y=a;
          FOR(t,i){
             auto [j,k]=left[lo(t)];y[j][k]=y[k][j]=-1;
          }
          if(seen.count(y))continue;
          Table best=y;int value=-100;
          do{
             Table v={};
             for(int j=0;j<6;j++)for(int k=0;k<6;k++)v[j][k]=y[p[j]][p[k]];
             seen.insert(v);
             
             int c=count(v[0].begin(),v[0].end(),1)-10*count(v[0].begin(),v[0].end(),-1);
             if(c>value)value=c,best=v;
          }while(next_permutation(p,p+6));
          assert(value>=-10);
          patterns.push_back(best);
       }
    }
}

