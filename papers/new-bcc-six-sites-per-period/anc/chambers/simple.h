#include "basearea.h"
long long tmp[20]={};
struct Full:Area{
    M bound,tw,mark,entered;
    int sw,amount,wallvertices,starset,T;
    int mulQ[64],fc[256],hits[256],sp[256],uses[45],ap[6];
    int rich[6];
    int A[64],length;
    bool check(M spoke){
       tmp[6]++;
       M D=spoke|tw;
       for(int i=0;i<colors;i++)for(int j=0;j<i;j++)if(pc(adj[i][j]&D)>2)return false;
       for(int f=0;f<m;f++)if(fc[f]){
          int r=fc[f]/2+hits[f];
          if(r>max(1,pc(D&F[f])))return false;
       }
       FOR(t,sel)if(mulQ[lo(t)]>=2){
          int k=lo(t);M v=Q[k]&~D;int z=0;
          int c=mask[k];
          while(c){
             int r=c&-c,last=0;
             while(r!=last){
                last=r;
                FOR(t,v){
                   auto e=a[lo(t)];
                   int bits=(1<<e.a)|(1<<e.b);
                   if(r&bits)r|=bits;
                }
             }
             c^=r;z++;
          }
          if(z<mulQ[k])return false;
       }
       FOR(t,sel)if(mulQ[lo(t)]==4){
          for(int f:fNo[lo(t)])if(fc[f]/2+hits[f]!=3)return false;
       }
       tmp[7]++;
       if(dual(sel,E,spoke,D,84))return false;
       tmp[8]++;
       if(rank==2)return true;
       Herm f;initArea(f,bound,wallvertices);
       int count=0,beta=0,wt[45]={},both[45]={},pub[45]={};
       FOR(t,sel)FOR(r,Q[lo(t)])wt[lo(r)]+=mulQ[lo(t)];
       for(int j=0;j<m;j++)if(fc[j]){
          if(fc[j]/2+hits[j]==3||(fc[j]/2+hits[j]==2&&pc(F[j]&D)==2))
              FOR(t,F[j]&D)both[lo(t)]++;
          FOR(t,sp[j]){
             int v=lo(t);count++;
             f.seam(F[j],F[j]&inc[v]);
             if(pc(sp[j]&color(F[j]))>0){
               FOR(t,F[j]&inc[v])if(!(sp[j]&color(t&-t)&~(1<<v)))pub[lo(t)]=1;
             }
             FOR(p,F[j])wt[lo(p)]+=1+bool(inc[v]&(p&-p));
          }
          f.opt(F[j],9);
       }
       for(int i=0;i<n;i++){
          int r=wt[i];
          if(D&bit(i)){
             int k=(bound&bit(i))&&!(twice&bit(i))?2:3;
             if(k==2&&pub[i])k=3;
             k=max(k,both[i]+bool(bound&bit(i))+bool(spoke&bit(i))-int((bound&~twice&bit(i))!=0));
             if(r<2*k)return false;
             beta+=4*k*(r-k)/r;
          }
          else if(r<3)return false;
          f.opt(bit(i),4,(D&bit(i))?1:0,1);
          if(spoke&bit(i)){
             f.opt(bit(i),8,4,2);f.opt(bit(i),16,12,3);f.opt(bit(i),9,6,2);f.opt(bit(i),25,15,6);
          }
          f.add(i,r);
       }
       f.B=4*count+beta;f.C=16*(count+amount);
       FOR(t,sel){
         int k=lo(t);f.opt(Q[k],16,mulQ[k]==4?5:mulQ[k]==3?4:mulQ[k]==2?3:0);
       }
       tmp[9]++;
       if(f.solve(120))return false;
       return true;
    }
    int orderv[6],nact;
    int cand[6][256],lenv[6];
    M after[6][257];
    bool fan(int k,M spoke,int z=0,M in=0,M out=0){
       if(k==nact)return check(spoke);
       int v=orderv[k];M w=inc[v]&bound;
       if((((in^out)&~(w&~twice))|(w&~(in|out)))&~after[v][z])return false;
       if(((in&out)&(w&~twice)))return false;
       if(z==lenv[v]){
           if((!w&&!in)||((in^out)!=(w&~twice))||((in|out)&w)!=w)return false;
           if(!w&&pc(in)<3)return false;
           return fan(k+1,spoke|in|out);
       }
       if(fan(k,spoke,z+1,in,out))return true;
       int f=cand[v][z];if(fc[f]/2+hits[f]>=3)return false;
       M x=F[f]&inc[v];if(x&spoke&~bound)return false;
       M r=x&-x,t=x^r;
       auto other=[&](int i){return a[i].a^a[i].b^v;};
       int u=other(lo(r)),y=other(lo(t));
       if(((v>u)^(v>y)^(u>y))!=(signs[f]<0))swap(r,t);
       if((r&in)||(t&out))return false;
       hits[f]++;sp[f]|=1<<v;
       bool ok=fan(k,spoke,z+1,in|r,out|t);
       sp[f]^=1<<v;hits[f]--;return ok;
    }
    bool test(){
       tmp[3]++;
       if(amount<=12)return false;
       tw=0;
       for(int j=0;j<n;j++){
           if(uses[j]&1)return false;
           if(uses[j]==4)tw|=bit(j);
       }
       for(int f=0;f<m;f++)if(fc[f]&1)return false;
       for(int j=0;j<colors;j++)if(ap[j]&&ap[j]!=2)return false;
       tmp[4]++;
       nact=0;
       for(int i=0;i<colors;i++)if(!ap[i]){
          orderv[nact++]=i;
          int &r=lenv[i];r=0;
          for(int f=0;f<m;f++)if(fc[f]&&fc[f]<6&&(F[f]&inc[i])&&!(inc[i]&F[f]&(tw|edge3))){
             cand[i][r++]=f;
          }
          if(!r)return false;
          after[i][r]=0;for(int j=r-1;j>=0;j--)after[i][j]=after[i][j+1]|(F[cand[i][j]]&inc[i]);
          if(inc[i]&bound&~after[i][0])return false;
       }
       sort(orderv,orderv+nact,[&](int i,int j){return lenv[i]<lenv[j];});
       tmp[5]++;
       return fan(0,bound);
    }
    bool assign(int r){
       if(r==length)return test();
       int i=A[r];M e=chosenQ[i];
       int l=-1;
       if(pc(e)==3)FOR(t,mask[i])if((inc[lo(t)]&e)==e)l=lo(t);
       int hi=l>=0?2-ap[l]:4;
       FOR(t,e)hi=min(hi,4-uses[lo(t)]);
       for(int f:fNo[i])hi=min(hi,6-fc[f]);
       int par=(odd&bit(i))?0:2;
       for(int f:fNo[i])if(!(faces[f]&unassigned[r+1])){
          int a=fc[f]%2?1:2;
          if(par&&a!=par)return false;
          par=a;
       }
       for(int p=max(1,par);p<=hi;p+=par?2:1){
          FOR(t,e)uses[lo(t)]+=p;
          for(int f:fNo[i])fc[f]+=p;
          if(l>=0)ap[l]+=p;
          amount+=p;mulQ[i]=p;
          bool ok=assign(r+1);
          FOR(t,e)uses[lo(t)]-=p;
          for(int f:fNo[i])fc[f]-=p;
          if(l>=0)ap[l]-=p;
          amount-=p;
          if(ok)return true;
       }
       return false;
    }
    M unassigned[65];
    bool compareNow(M wall,M db,int star,int w)override{
       tmp[0]++;
       if(rank<2&&solve(wall,db,w))return false;
       tmp[1]++;
       bound=wall;wallvertices=w;starset=star;
       fill_n(fc,m,0);fill_n(sp,m,0);fill_n(hits,m,0);
       fill_n(uses,n,0);fill_n(ap,colors,0);
       amount=0;length=steps;unassigned[steps]=0;
       for(int j=steps-1;j>=0;j--){
           A[j]=order[j];unassigned[j]=unassigned[j+1]|bit(A[j]);
       }
       if(!assign(0))return false;
       tmp[2]++;
       return Orient::compareNow(wall,db,star,w);
    }
};

