double score[6][6][6][7];
void prepare(){
  for(int a=1;a<=5;a++)for(int b=1;b<=5;b++)for(int c=1;c<=5;c++)for(int q=0;q<7;q++){
    double y=0,h=0;
    for(int u:opts[a][1])for(int v:opts[b][1]){
       y+=popcount(adj[c][q][u][v]);h+=opts[c][1].size();
    }
    score[a][b][c][q]=y==0?-1e8:log(y/h);
  }
}
string arrange(string s){
  counts(s);
  double cost[6][6]={},points[64]={};
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
    int u=typ[i][j];assert(u>0);
    cost[i][j]=cost[j][i]=log(opts[u][1].size());
    for(int k=j+1;k<6;k++){
       int h=(1<<i)+(1<<j)+(1<<k);
       points[h]=score[u][typ[i][k]][typ[j][k]][face[i][j][k]];
       if(points[h]<-1e5)return "";
    }
  }
  int p[6]={0,1,2,3,4,5},b[6];
  double best=1e10;
  do{
     if(typ[p[0]][p[1]]!=5)continue;
     double u=0,x=0,z=0;
     for(int j=2;j<6;j++)for(int i=0;i<j;i++){
        u+=cost[p[i]][p[j]]-(i?0:log(8));
        for(int h=0;h<i;h++)
          u+=points[(1<<p[i])+(1<<p[j])+(1<<p[h])];
        if(i>=2)for(int a=0;a<i;a++)for(int d=a+1;d<i;d++){
           int r=63-(1<<p[i])-(1<<p[j])-(1<<p[a])-(1<<p[d]);
           int A=countr_zero((unsigned)r),B=countr_zero((unsigned)r&(r-1));
           if(typ[A][B]<=4)u-=.6;
        }
        x+=u;z=max(z,u);
     }
     double l=x+4*z;
     if(l<best){best=l;copy(p,p+6,b);}
  }while(next_permutation(p,p+6));
  assert(best<1e10);s.clear();
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)s+=char('0'+typ[b[i]][b[j]]);
  for(int i=1;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)
     s+=char('0'+delta[(1<<b[i])+(1<<b[j])+(1<<b[k])]);
  return s;
}
