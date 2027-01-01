
U need;
Q odd;
bool align(Q s){
    U edge=0;int d[60]={},shift[30]={};need=0;
    Q seen=s&-s,queue=seen;
    bool pos[6][260]={};
    int v=0,count=0;
    while(queue){
       int i=low(queue);queue&=queue-1;
       for(Q t=adj[i]&s;t;t&=t-1){
          int j=low(t);
          if((seen>>j)&1){
             if(d[j]!=d[i]+dist[i][j])return false;
          }else{
             seen|=Q(1)<<j;queue|=Q(1)<<j;
             d[j]=d[i]+dist[i][j];
          }
       }
       for(auto [a,b]:list[i]){
          int h=d[i]+b;assert(abs(h)<=125);
          if(!pos[a][h+128]){
              pos[a][h+128]=true;
              v|=1<<a;count++;
          }
          for(U t=pairmask[i];t;t&=t-1)if(labels[low(t)].i==a){
              int k=low(t);U m=1U<<k;
              if((edge&m)&&shift[k]!=h)need|=m;
              edge|=m;shift[k]=h;
          }
       }
    }
    if(s!=seen||count<8||v!=63||(wall&need))return false;
    odd=s;
    for(;;){
       Q once=0,twice=0;
       for(Q t=odd;t;t&=t-1){Q r=facebits[low(t)];twice|=once&r;once|=r;}
       Q z=odd;
       for(Q t=z;t;t&=t-1)if(facebits[low(t)]&~twice)odd^=t&-t;
       if(odd==z)break;
    }
    return true;
}

