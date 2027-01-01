U indexTri[60];
Q skip3[3][1024]={};
Face tr[60];
void make(){
   set<Face> t;
   for(auto f:list)for(int j=0;j<4;j++){
      Face x;assert(f.size()==4);for(int i=0;i<4;i++)if(i!=j)x.push_back(f[i]);t.insert(norm(x));
   }
   assert(t.size()==60);
   int z=0;
   for(auto &f:t){
      tr[z]=f;U p=0;for(auto x:f)for(auto y:f)if(x.a<y.a)p|=1<<bit(line(x,y));
      indexTri[z]=p;
      for(U r=p;r;r&=r-1)skip3[low(r)/10][1U<<(low(r)%10)]|=Q(1)<<z;
      z++;
   }
   for(int i=0;i<3;i++)for(U m=1;m<1024;m++)
       skip3[i][m]=skip3[i][m&(m-1)]|skip3[i][m&-m];
}
Q facesFor(U e){
    U z=~e&((1U<<30)-1);
    return all&~(skip3[0][z&1023]|skip3[1][(z>>10)&1023]|skip3[2][z>>20]);
}
bool big(Q G){
   int d[60]={};
   while(popcount(G)>=5){
     Q seen=G&-G,queue=seen;
     bool wrap=false;
     while(queue){
       int i=low(queue);queue&=queue-1;
       for(Q t=adj[i]&G;t;t&=t-1){
           int j=low(t);
           if(!(seen>>j&1)){seen|=Q(1)<<j;queue|=Q(1)<<j;d[j]=d[i]+dist[i][j];}
           else if(d[j]!=d[i]+dist[i][j])wrap=true;
       }
     }
     G^=seen;
     if(popcount(seen)<5)continue;
     int v=0,cnt=0;bool pos[6][260]={};
     for(Q t=seen;t;t&=t-1){
        int i=low(t);for(auto [a,b]:list[i]){
           int h=d[i]+b;
           assert(abs(h)<=125);
           if(!pos[a][h+128]){pos[a][h+128]=true;cnt++;v|=1<<a;}
        }
     }
     if(v!=63)continue;
     if(wrap)return true;
   }
   return false;
}
int interior=63;
long long screening[20]={};
bool valid(U used,Q cand){
   if(popcount(cand)<5)return false;
   Q B=facesFor(used);
   U one=0,two=0;
   for(Q r=B;r;r&=r-1){
      U f=indexTri[low(r)];
      two|=one&f;one|=f;
   }
   if(one!=used||((two|wall)!=used))return false;
   screening[0]++;
   U cover=0;for(Q r=cand;r;r&=r-1)cover|=pairmask[low(r)]; if(cover!=used)return false; if(!big(cand))return false;
   screening[1]++;
   return true;
}
#include "cover.h"
bool final(U A,Q can,Fit&p){
   U dependent=0;for(Q r=can;r;r&=r-1)dependent|=pairmask[low(r)];
   U mark=wall|(A&~dependent);
   Fit init=p;
   for(U t=A;t;t&=t-1){
      int i=low(t);
      init.basic(labels[i],mark>>i&1);
   }
   init.opt.push_back({4,1024,{}});
   Q faces=facesFor(A);
   tri.clear();
   for(Q r=faces;r;r&=r-1){
     auto &g=tr[low(r)];
     tri.insert(g);
   }
   Fit attempt=init;
   if(attempt.solve())return true;
   screening[2]++;
   CheckFans v;bool ok=v.run(init,vector<Edge>(labels,labels+popcount(wall)));
   screening[3]+=v.checked;
   if(!ok){screening[4]++;ok=choose(A,can,p);if(!ok)screening[5]++;}
   return ok;
}
