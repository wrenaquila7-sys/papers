#include "sector.h"
struct Orient:Cut{
    struct Option{M ch;int star;int pm;};
    int order[64],ncand[64];
    Option choices[64][7];
    int signs[256]={},fv[64][4],assigned[64];
    M seen[45],toGo[64],multi[64];
    int steps;
    M term=0;
    long long tried=0;
    bool initOptions(){
       steps=0;
       M seen=0,rest=sel,fresh=0;
       while(rest){
          int top=-10000,p=-1;
          FOR(t,rest){
             int i=lo(t);M z=Q[i];
             int cnt=pc(z&fixed);
             int s=pc(z&no)+cnt+pc(z&seen)*4;
             int k=0;
             for(int j:fNo[i])k+=!!(faces[j]&~rest&sel);
             if(seen&&!k)continue;
             if(k*32+s>top)top=k*32+s,p=i;
          }
          assert(p>=0);
          rest^=bit(p);seen|=Q[p];
          int r=0;
          FOR(t,mask[p]){
              int i=lo(t);
              M b=Q[p]&~inc[i];
              for(int f:fNo[p])if(F[f]==b)fv[p][r]=f;
              r++;
          }
          int l=0;
          for(int c=1;c<8;c++){
             int u=0;int bits=mask[p];
             for(int r=0;r<4;r++){
                if(c>>r&1)u|=bits&-bits;
                bits&=bits-1;
             }
             if(pc(u)==3)u^=mask[p];
             M ch=0;
             if(pc(u)==1)ch=inc[lo(u)]&Q[p];
             else{
                M both=0;
                FOR(z,u)both^=inc[lo(z)];
                ch=Q[p]&~both;
             }
             assert(pc(ch)==(pc(u)==1?3:2));
             if(ch&fixed)continue;
             int a=pc(u)==1?u:0;
             if(a&&(ng[lo(a)]>1||(inc[lo(a)]&fixed)))continue;
             choices[p][l++]={ch,a,c^10};
          }
          if(!l)return false;
          order[steps++]=p;ncand[p]=l;
       }
       toGo[steps]=multi[steps]=0;
       for(int j=steps-1;j>=0;j--){
          int i=order[j];
          M v=0;for(int r=0;r<ncand[i];r++)v|=choices[i][r].ch;
          toGo[j]=toGo[j+1]|v;
          multi[j]=multi[j+1]|(v&toGo[j+1]);
       }
       return !(no&~toGo[0]);
    }
    M chosenQ[64];
#include "rim.h"
    bool done(M wall,M db,int star){
       M ones=wall&~twice;
       if(rank<2&&pc(wall)+pc(wall&twice)<(rank?4:3))return false;
       if(rank==2&&colors<6&&!wall)return false;
       int w=0;
       for(int i=0;i<colors;i++)if(wall&inc[i]){
          w++;
          if(star>>i&1)return false;
          for(int j=0;j<ng[i];j++)if(edgeDegree(wall,i,j)!=2)return false;
       }else if(ng[i]>1)return false;
       if((rank!=2||w)&&nc+colors-w+2*rank-2>2*colors-(colors<6))return false;
       FOR(z,twice){
          int k=lo(z);M p=by[k]&sel,r=group[k],t=p^r;
          if(wall&bit(k)){
             auto side=[&](M part){
                int i=lo(part);
                for(int f:fNo[i])if(F[f]&bit(k)){
                   int opp=0;FOR(t,F[f])if(lo(t)!=k){auto g=a[lo(t)];opp^=(1<<g.a)|(1<<g.b);}
                   int sign=0;
                   for(int j=0;j<colors;j++)if((F[f]&inc[j])&&j>a[k].a&&j<a[k].b)sign^=1;
                   return signs[f]*(sign?-1:1);
                }
                assert(false);return 0;
             };
             if(side(r)==side(t))return false;
          }else{
             auto okay=[&](M v){
                int d=0;FOR(t,v)if(chosenQ[lo(t)]&bit(k))d+=(odd&t&-t)?1:2;
                return d>0&&d<=2;
             };
             if(!okay(r)||!okay(t))return false;
             db|=bit(k);
          }
       }
       if(crosses(wall))return false; counters[18]++;
       if(dual(sel,E,wall,db,48))return false;
       return compareNow(wall,db,star,w);
    }
    virtual bool compareNow(M wall,M db,int star,int w){
       counters[19+rank]++;
       if(out++<50){
         cout<<"case "<<n<<" "<<q<<" "<<rank<<" "<<nv<<" "<<sel<<" "<<odd<<" "<<wall<<" "<<db<<" "<<star;
         for(auto t:code)cout<<" "<<t;cout<<"\n";
       }
       return true;
    }
    bool dfs(int i,M one,M two,M three,M four,int star,int doubleStar){
       M w=edges&~(toGo[i]|one);
       if(w&no)return false;
       if(twice&~(two|w|toGo[i]))return false;
       for(int v=0;v<colors;v++)if(ng[v]>1||(inc[v]&w)){
          if(star>>v&1)return false;
          for(int j=0;j<ng[v];j++)if(edgeDegree(w,v,j)>2||edgeDegree(~(one|no),v,j)<2)return false;
       }
       if(i==steps){
          counters[17]++;
          return done(w,three,star);
       }
       int p=order[i];bool a=odd&bit(p);
       int ref=0,used=0;for(int r=0;r<4;r++){
          int t=signs[fv[p][r]];
          if(t){used|=1<<r;if(t>0)ref|=1<<r;}
       }
       assert(used||i==0);
       for(int k=0;k<ncand[p];k++){
          auto [z,l,b]=choices[p][k];
          if(z&(a?four:three))continue;
          if(l&(a?doubleStar:star))continue;
          if((ref^b)&used)b^=15;
          if((ref^b)&used)continue;
          for(int r=0;r<4;r++)if(!(used>>r&1))signs[fv[p][r]]=(b>>r&1)?1:-1;
          assigned[p]=b;chosenQ[p]=z;
          counters[16]++;
          bool u=a?dfs(i+1,one|z,two|(one&z),three|(two&z),four|(three&z),star|l,doubleStar|(star&l))
              :dfs(i+1,one|z,two|z,three|(one&z),four|(two&z),star|l,doubleStar|l);
          for(int r=0;r<4;r++)if(!(used>>r&1))signs[fv[p][r]]=0;
          if(u)return true;
       }
       return false;
    }
    void tail(M s)override{
       if(!initOptions())return;
       counters[15]++;
       dfs(0,0,0,0,0,0,0);
    }
};

