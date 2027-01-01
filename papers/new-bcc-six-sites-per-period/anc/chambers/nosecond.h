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
    
    bool checkFans(M y,long long *z,int S){
       z[8]++;
       struct Choice{M spokes; vector<array<int,3>> p;};
       vector<Choice> opts[8];
       int order[8];
       for(int i=0;i<8;i++){
          order[i]=i;
          int allow=0;
          for(int j=0;j<8;j++)if(i!=j&&(ed(i,j)&y))allow|=1<<j;
          for(int sub=allow;;sub=(sub-1)&allow){
             Choice a{};
             int l=(i+1)%8;bool ok=true;
             for(int j=2;j<8;j++){
                int k=(i+j)%8;
                if(j!=7&&!(sub>>k&1))continue;
                if(!(ed(l,k)&(rim|y))){ok=false;break;}
                M w=ed(i,k)|ed(i,l)|ed(l,k);
                bool avail=false;
                for(auto q:QL)if(!(q.mask&~(y|rim))&&!(w&~q.mask)){avail=true;break;}
                if(!avail){ok=false;break;}
                a.p.push_back({idx[id[i][l]],idx[id[i][k]],idx[id[l][k]]});
                if(j!=7)a.spokes|=bit(idx[id[i][k]]);
                l=k;
             }
             if(ok)opts[i].push_back(a);
             if(!sub)break;
          }
          if(opts[i].empty())return false;
       }
       sort(order,order+8,[&](int i,int j){return opts[i].size()<opts[j].size();});
       auto visit=[&](auto&& visit,int d,int s)->bool{
          if(d==8){
             z[10]++;
             if(dual(bit(s)-1,bit(n)-1,um,0,300)||tight(s,450))return false;
             return true;
          }
          for(auto &a:opts[order[d]]){
             if((a.spokes&um)||pc(um|a.spokes)>18)continue;
             um|=a.spokes;
             int l=s;
             for(auto [i,j,k]:a.p){
                assert(l<63);
                extra[l]=bit(i)|bit(j);Q[l]=extra[l]|bit(k);l++;
             }
             if(blocks()&&!pay(l)&&visit(visit,d+1,l))return true;
             um^=a.spokes;
          }
          return false;
       };
       return visit(visit,0,S);
    }
    #include "nocut.h"
