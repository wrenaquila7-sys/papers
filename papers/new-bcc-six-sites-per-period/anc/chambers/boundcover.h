Q facebits[60]={};
#include "align.h"
bool after(U A,Q support,Q allT,Q added,Fit&p){
    U mark=wall,one=0,two=0;
    for(Q r=added;r;r&=r-1)mark|=indexTri[low(r)];
    for(Q r=allT|added;r;r&=r-1){
        U x=indexTri[low(r)];
        two|=one&x;one|=x;
    }
    if(need&mark)return true;mark|=need;
    if(one!=A||(two|wall)!=A)return true;
    screening[7]++;
    tri.clear();cells.clear();edges.clear();
    for(Q r=support;r;r&=r-1)add(list[low(r)],1);
    for(Q r=added;r;r&=r-1)tri.insert(tr[low(r)]);
    Fit v=p;
    for(U t=A;t;t&=t-1){int j=low(t);v.basic(labels[j],mark>>j&1);}
    v.opt.push_back({4,1024,{}});
    for(Q r=allT|added;r;r&=r-1){
       int k=low(r);
       Face &f=tr[k];Edge a=line(f[0],f[1]),b=line(f[1],f[2]),c=line(f[0],f[2]);
       v.triple(a,b,c);
       if(added>>k&1){
           Cost c0{144,20480,{{a,15},{b,15},{c,15}}};
           v.opt.push_back(c0);
           v.put(c0);
       }
    }
    for(Q u=support;u;u&=u-1){
       auto &f=list[low(u)];Cost c{16,(u&-u&odd)?0:768,{}};
       for(int i=0;i<4;i++)for(int j=0;j<i;j++)c.w.push_back({line(f[i],f[j]),1});
       v.opt.push_back(c);
    }
    Fit test=v;if(test.solve())return true;
    screening[8]++;
    CheckFans z;
    if(z.run(v,vector<Edge>(labels,labels+popcount(wall))))return true;
    screening[9]++;
    return false;
}
bool choose(U A,Q can,Fit&p){
    assert(popcount(can)<=32);
    Q avail=facesFor(A);
    for(Q t=can;t;t&=t-1){
       int i=low(t);facebits[i]=0;
       for(Q u=avail;u;u&=u-1)if(!(indexTri[low(u)]&~pairmask[i]))facebits[i]|=u&-u;
       assert(popcount(facebits[i])==4);
    }
    for(Q sub=can;sub;sub=(sub-1)&can){
       if(!align(sub))continue;
       screening[6]++;
       Q allT=0;for(Q t=sub;t;t&=t-1)allT|=facebits[low(t)];
       if(!after(A,sub,allT,0,p))return false;
       if(popcount(wall)==5)for(Q t=avail&~allT;t;t&=t-1){
          if(!after(A,sub,allT,t&-t,p))return false;
       }
    }
    return true;
}
