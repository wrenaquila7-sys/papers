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
    int xx[8],yy[8],cc[8],ref[28],outsideN;
    int faceCount=0;
    bool pushout(M h){
       FOR(t,h){
           auto [i,j,r,s]=es[lo(t)];
           if(cc[i]==cc[j])return false;
           ref[lo(t)]=n;
           push(cc[i],cc[j],xx[j]-xx[i],yy[j]-yy[i]);
           if(!addOK(n-1))return false;
       }
       return true;
    }
    bool pay(int s){
       return dual(bit(s)-1,bit(n)-1,um,0,48);
    }
    #include "outerfan.h"
    #include "cfan.h"
    bool other(M y,long long *z,M tr,M marked){
        // the correspondence of rim edges is set before this function
        n=outsideN;um=baseUM;
        if(!pushout(tr))return false;
        FOR(t,marked)um|=bit(ref[lo(t)]);
        if(!blocks())return false;
        int s=0;
        for(int i=0;i<8;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
            M m=ed(i,j)|ed(i,k)|ed(j,k);
            if(m&~(rim|marked))continue;
            M h=0;
            FOR(t,m)h|=bit(ref[lo(t)]);
            assert(pc(h)==3);
            FOR(t,h){
               extra[s]=h^(t&-t);Q[s]=h;s++;
            }
        }
        z[6]++;
        if(pay(s))return false;
        z[7]++;
        auto more=[&](auto&& more,M todo,M avail,M used)->bool{
            if(!todo){allExt=avail;markedExt=marked;return checkFans(y,z,s);}
            M k=todo&-todo;
            int n0=n;
            for(auto q:QL)if(k&q.chg){
                M newbit=q.chg^k;
                if(newbit&(tr|used))continue;
                bool no=false;
                FOR(t,q.mask&~avail)if(crosses[lo(t)]&marked){no=true;break;}
                if(no)continue;
                n=n0;
                if(pushout(q.mask&~avail)&&!pay(s)&&more(more,todo^k,avail|q.mask,used|newbit))return true;
            }
            n=n0;
            return false;
        };
        return more(more,tr^marked,rim|tr,0);
    }

    #include "cout.h"
