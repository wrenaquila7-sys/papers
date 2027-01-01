
    Edge ray[9];
    M fans[6]={};
    int placed=0,ready=0;
    bool surrounds(int m){
        for(int i=0;i<m;i++){
            auto [a,b,x,y]=ray[i];if(!x&&!y)continue;
            bool hi=false,lo=false;
            for(int j=0;j<m;j++){
               int f=x*ray[j].y-y*ray[j].x;
               hi|=f>0;lo|=f<0;
            }
            if(!hi&&!lo&&target-m<2)return false;
            if((!hi||!lo)&&target==m)return false;
        }
        if(m>=target-2){
           bool ok=false;for(int i=0;i<m;i++)if(ray[i].x||ray[i].y)ok=true;
           if(!ok)return false;
        }
        return true;
    }
    struct H{
       int a[6][6];
       void init(){for(int i=0;i<6;i++)for(int j=0;j<6;j++)a[i][j]=i==j?0:100000;}
       bool cap(int i,int j,int k){
           if(k>=a[i][j])return true;
           if(k+a[j][i]<0)return false;
           for(int v=0;v<6;v++){
              int r=a[v][i]+k;
              if(r<a[v][j])for(int w=0;w<6;w++)a[v][w]=min(a[v][w],r+a[j][w]);
           }
           return true;
       }
    };
    bool side(H &h,int a,int b,int want){
       if(!want)return true;
       int r=lo(want),i=r/2,m=want^(1<<r);
       FOR(t,fans[i]){
           Edge e=E[lo(t)].from(i);if(r&1)e=e.rev();
           int x=-1-10000*(a*e.x+b*e.y);
           if(h.a[e.a][e.b]<=x)return side(h,a,b,m);
           if(h.a[e.b][e.a]+x<0)continue;
           H z=h;if(z.cap(e.a,e.b,x)&&side(z,a,b,m))return true;
       }
       return false;
    }
    bool project(int a,int b,int r,int u){
       H h;h.init();
       for(int k=0;k<n;k++){
          auto e=E[k];int f=(um>>k&1)?r:u;
          int t=10000*(a*e.x+b*e.y);
          if(!h.cap(e.a,e.b,10*f-t)||!h.cap(e.b,e.a,10*f+t))return false;
       }
       return side(h,a,b,ready);
    }
    bool early(){
       int d=0;
       for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(pc(um&adj[i][j])==2)d++;
       return project(1,0,608,940)&&project(0,1,d?483:608,d?607:940);
    }

