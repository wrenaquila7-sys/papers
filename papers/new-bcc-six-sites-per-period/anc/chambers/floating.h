
    struct Option{M use,ray;vector<array<int,3>> tri;};
    struct Vertex{vector<Option> choice;int src;};
    struct Polygon{
        int g,b;M pool;
        int pos[13][13];
        vector<array<M,3>> quadr;
    };
    vector<Polygon> figs;
    vector<Vertex> va;
    int where[64];Edge labels[64];
    M chosen;int sizeD;
    M token(int b){return b<0?0:bit(b);}
    int label(int b){return b<0?~b:where[b];}
    M support(M avail){
        for(auto &p:figs){
           int g=p.g;
           M mask=p.pool&avail;
           if(pc(mask)<2*(p.b+3*(g-p.b)-3))return 0;
           while(true){
              M a=0,b=0;
              for(auto t:p.quadr)if(!(t[0]&~mask)){a|=t[1];b|=t[2];}
              if(b!=bit(p.b)-1||pc(a)<2*(p.b+3*(g-p.b)-3)||((p.pool&chosen)&~a))return 0;
              if(a==mask)break;
              mask=a;
           }
           avail=(avail&~p.pool)|mask;
        }
        return avail;
    }
    bool create(const Cell& c,int s,int in){
       Polygon p{};int g=p.g=c.size(),bdy=p.b=g-in;
       M allowed=0;
       for(int i=0;i<g;i++)for(int j=i+1;j<g;j++){
           auto b=edge(c[i],c[j]);int h;
           if(j<bdy&&(j==i+1||j==i+bdy-1)){
              int k=match(b);assert(k>=0);
              h=~k;
           }else{
              h=sizeD++;assert(sizeD<64);
              p.pool|=bit(h);labels[h]=b;
              if(can(b)){
                 push(b);
                 if(!dualtest(s,45))allowed|=bit(h);
                 n--;
              }
           }
           p.pos[i][j]=p.pos[j][i]=h;
       }
       for(int i=0;i<g;i++)for(int j=i+1;j<g;j++)
         for(int k=j+1;k<g;k++)for(int l=k+1;l<g;l++){
            int v[4]={i,j,k,l};M colors=0;
            for(int h:v)colors|=bit(c[h].i);
            if(pc(colors)<4)continue;
            M change=token(p.pos[i][k])|token(p.pos[j][l]),use=change,rays=0;
            for(int m=0;m<4;m++){
                int a=v[m],b=v[(m+1)%4],e=p.pos[a][b];
                if(e>=0)use|=bit(e);
            }
            for(int t=0;t<4;t++)for(int u=t+1;u<4;u++)if(p.pos[v[t]][v[u]]<0)rays|=bit(v[u]-v[t]==1?v[t]:v[u]);
            if(use&~allowed)continue;
            for(int a=0;a<3;a++){
               if(l<bdy&&a!=1)continue;
               M d=token(p.pos[i][v[1+a]])|token(p.pos[v[1+(a+1)%3]][v[1+(a+2)%3]]);
               if(pc(d)==2)p.quadr.push_back({use,d,rays});
            }
         }
       figs.push_back(move(p));
       return true;
    }
    #include "floatfan.h"
    M update(M avail){
       M m=chosen;
       FOR(a,avail&~chosen){
          int k=lo(a);
          if(can(labels[k]))m|=bit(k);
       }
       return support(m);
    }
    bool add(M mask){
       FOR(a,mask&~chosen){
          int k=lo(a);
          if(!can(labels[k]))return false;
          where[k]=push(labels[k]);
       }
       chosen|=mask;
       return true;
    }
    bool complete(M avail,int s){
       cnt[8]++;
       if(dualtest(s,300)||tight(s,350))return true;
       cnt[9]++;
       if(!support(chosen)){
          M extra=avail&~chosen;
          while(extra){
             M v=extra&-extra;
             extra^=v;
             int old=n;auto save=chosen;
             if(add(v)&&!dualtest(s,54)){
                M rest=update(chosen|extra);
                if(rest&&!complete(rest,s))return false;
             }
             n=old;chosen=save;
          }
          return true;
       }
       cnt[10]++;
       return false;
    }
    bool pick(int d,M avail,M marked,int s){
       if(d==va.size()){
          assert(s>=pc(um));
          if(s-pc(um)==9&&s<21)return true;
          return complete(avail,s);
       }
       int old=n;M save=um,before=chosen;
       for(auto &a:va[d].choice){
          if((a.ray&marked)||(a.use&~avail)||pc(um)+pc(a.ray)>16)continue;
          cnt[6]++;
          if(add(a.use)){
             FOR(r,a.ray)um|=bit(where[lo(r)]);
             if(blocks()){
                int t=s;
                for(auto [i,j,k]:a.tri)cost(t,label(i),label(j),label(k));
                if(!dualtest(t,56)){
                   M further=update(avail);
                   if(further){
                     cnt[7]++;
                     if(!pick(d+1,further,marked|a.ray,t))return false;
                   }
                }
             }
          }
          n=old;um=save;chosen=before;
       }
       return true;
    }
    bool search(const Region& cells,int s){
       va.clear();figs.clear();chosen=0;sizeD=0;
       for(auto &c:cells)if(c.size()>3)create(c,s,&c==&cells[0]?interior:0);
       M possible=support(bit(sizeD)-1);if(!possible)return true;
       cnt[3]++;
       for(auto &p:figs)if(!fans(p,possible))return true;
       cnt[4]++;
       sort(va.begin(),va.end(),[](auto &a,auto &b){return a.choice.size()<b.choice.size();});
       return pick(0,possible,0,s);
    }

