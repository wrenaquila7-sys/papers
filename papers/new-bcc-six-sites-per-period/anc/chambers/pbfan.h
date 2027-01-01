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
             return finishExt(s);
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

