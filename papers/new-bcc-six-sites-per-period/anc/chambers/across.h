
    int tail[45];
    bool winds(int a,int b){
        int z[6]={};
        for(int k=1;k<=6;k++){
            bool change=false;
            auto take=[&](Edge e){
                int v=z[e.a]+a*e.x+b*e.y;
                if(z[e.b]<v)z[e.b]=v,change=true;
            };
            FOR(t,um){
                int i=lo(t);
                if(i<wallnum){take(E[i]);take(E[i].rev());}
                else take(E[i].from(tail[i]));
            }
            if(!change)return false;
        }
        return true;
    }
    bool checkAll(int s){
       if(dualtest(s,200))return true;
       if(!winds(1,0)||!winds(-1,0)||!winds(0,1)||!winds(0,-1))return true;
       return tight(s,420);
    }
    bool complete(int s,int start){
       if(n>=36-wallnum){
          if(checkAll(s))return true;
          return false;
       }
       if(!makeBounds())return true;
       vector<int> possible;
       for(int k=start;k<countD;k++)if(live[k]&&where[k]<0&&can(cand[k])&&offer(cand[k],false))
           possible.push_back(k);
       int need=36-wallnum-n;
       for(int j=0;j+need<=possible.size();j++){
           int k=possible[j];where[k]=push(cand[k]);
           cnt[11]++;
           if(!dualtest(s,52)&&!complete(s,k+1))return false;
           where[k]=-1;n--;
       }
       return true;
    }

