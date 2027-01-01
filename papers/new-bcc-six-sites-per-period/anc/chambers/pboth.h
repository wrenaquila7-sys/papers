    bool addOK(int k){
        int ct=1,ma=bool(um&bit(k));
        for(int i=0;i<k;i++)if(E[k].a==E[i].a&&E[k].b==E[i].b){
           if(E[k]==E[i])return false;
           ct++;ma+=bool(um&bit(i));
        }
        return ct<3||ct==3&&!ma;
    }
    bool blocks(){
        int g=0,h=0,s=0,deg[6]={};
        FOR(a,um)FOR(b,a&(a-1)){
            auto e=E[lo(a)],v=E[lo(b)];
            if(e.a==v.a&&e.b==v.b){
                int x=e.x-v.x,y=e.y-v.y;
                if(g*y!=h*x)return false;
                g=x;h=y;
                deg[e.a]++;deg[e.b]++;
                if(++s>3)return false;
            }
        }
        int t=0;for(int i:deg)if(i>1){if(i>2||t)return false;t++;}
        for(int k=0;k<n;k++)if(um&bit(k)){
            int ct=0;for(int i=0;i<n;i++)if(E[k].a==E[i].a&&E[k].b==E[i].b)ct++;
            if(ct>2)return false;
        }
        return true;
    }
    #include "octtight.h"
    #include "pbfan.h"
    #include "po.h"
