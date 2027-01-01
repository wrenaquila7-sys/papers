
    int anchor=0;
    struct Limits{
       int hi[6][6];
       bool ok;
       void init(){
          ok=true;
          for(int i=0;i<6;i++)for(int j=0;j<6;j++)hi[i][j]=i==j?0:1000000;
       }
       bool cap(int i,int j,int w){
          if(w>=hi[i][j])return true;
          if(w+hi[j][i]<0)return false;
          for(int u=0;u<6;u++){
              int v=hi[u][i]+w;
              if(v<hi[u][j])for(int h=0;h<6;h++)hi[u][h]=min(hi[u][h],v+hi[j][h]);
          }
          return true;
       }
       bool fits(Edge e,bool m,int bin,bool fix){
          int v=bin<0?e.y*2000:2000*e.x+(-900+bin*200)*e.y;
          int a=bin<0?(m?483:607)*cut:(m?1090:1680)+abs(e.y)*100;
          if(fix)return cap(e.a,e.b,a-v)&&cap(e.b,e.a,a+v);
          return a-v+hi[e.b][e.a]>=0&&a+v+hi[e.a][e.b]>=0;
       }
    } bx[10],by;
    bool makeBounds(){
        if(!wrap)return true;
        by.init();
        for(int k=0;k<n;k++)if(!by.fits(E[k],um>>k&1,-1,true))return false;
        bool ok=false;
        for(int b=0;b<10;b++){
           auto &h=bx[b];h.init();if(interior){assert(h.cap(5,anchor,1000)&&h.cap(anchor,5,1000));}
           for(int k=0;k<n;k++)if(!h.fits(E[k],um>>k&1,b,true)){h.ok=false;break;}
           ok|=h.ok;
        }
        return ok;
    }
    bool offer(Edge e,bool spoke){
       if(!wrap)return true;
       if(!by.fits(e,spoke,-1,false))return false;
       for(int b=0;b<10;b++)if(bx[b].ok&&bx[b].fits(e,spoke,b,false))return true;
       return false;
    }

