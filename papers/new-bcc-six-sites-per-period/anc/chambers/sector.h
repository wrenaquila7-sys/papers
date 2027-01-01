#include "choose.h"
struct Cut:Choose{
    M sel=0,fixed=0,twice=0,no=0;
    M block[6][32],extra[6][32],link[6][32],group[45];
    int ng[6],nc,nf;
    int lower[256];
    M closedSet[6][32];
    int color(M e){int y=0;FOR(r,e){auto t=a[lo(r)];y|=1<<t.a|1<<t.b;}return y;}
    M soc(int k,M s){
        M b=s&-s,go=b;
        while(go){
           int i=lo(go);go^=bit(i);
           for(int j:fNo[i])if(F[j]&bit(k)){
               M r=faces[j]&s&~b;b|=r;go|=r;
           }
        }
        return b;
    }
    M socV(int k,M s){
        M b=s&-s,go=b;
        while(go){
           int i=lo(go);go^=bit(i);
           for(int j:fNo[i])if(F[j]&inc[k]){
               M r=faces[j]&s&~b;b|=r;go|=r;
           }
        }
        return b;
    }
    int edgeDegree(M z,int i,int j){return pc(z&block[i][j])+pc(z&extra[i][j]);}
    bool initCut(M s){
        sel=s;fixed=twice=0;no=edge3;
        for(int k=0;k<n;k++){
            M p=by[k]&s;
            group[k]=soc(k,p);
            p^=group[k];
            if(p){
               if(soc(k,p)!=p)return false;
               twice|=bit(k);
            }
        }
        nc=0;nf=0;
        for(int i=0;i<colors;i++){
           M q=members[i]&s,t=0;ng[i]=0;
           while(q){
              M v=socV(i,q);q^=v;
              M l=0;FOR(p,v)l|=Q[lo(p)];l&=inc[i];
              fixed|=l&t;t|=l;
              int j=ng[i]++;assert(j<32);
              block[i][j]=l;link[i][j]=v;
           }
           nc+=ng[i];
           if(ng[i]>1)nf++;
        }
        if(fixed&no)return false;
        if(nc>2*colors+2-2*rank-(colors<6))return false;
        for(int i=0;i<colors;i++)for(int j=0;j<ng[i];j++){
           M l=block[i][j];
           M dup=twice&l;
           for(int k=0;k<ng[i];k++)if(k!=j)dup&=~block[i][k];
           extra[i][j]=dup;
           if(edgeDegree(fixed,i,j)>2)return false;
           if(ng[i]>1){
              if(pc(l&~no)<2)return false;
              no|=dup;
              if(pc(l&~no)<2)return false;
              if(pc(l&~no)==2)fixed|=l&~no;
           }
        }
        if(fixed&no)return false;
        return true;
    }
    bool cheap(){
       for(int r=0;r<m;r++)if(faces[r]&sel){
          M z=faces[r]&sel;
          lower[r]=pc(z)-pc(z&odd)/2;
       }
       M ban=edge3;
       FOR(t,sel){
          int k=lo(t),bad=0;
          for(int f:fNo[k])if(pc(faces[f]&sel)==1&&pc(F[f]&ban)>=2)bad++;
          if(bad>=2)return false;
       }
       return true;
    }
    virtual void tail(M s){
       Choose::report(s);
    }
    void report(M s)override{
       sel=s;
       if(!cheap())return;
       counters[10]++;
       if(!initCut(s))return;
       counters[11]++;
       if(fixed&&dual(s,E,fixed,0,32))return;
       counters[12+rank]++;
       tail(s);
    }
};

