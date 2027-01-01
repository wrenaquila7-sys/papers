#include "head.h"
#include "cuts.h"
const int seq[10]={0,1,4,2,5,7,3,6,8,9};
#include "topology.h"
#include "needs.h"
struct Faces:Restrict{Demand dm[3];M hit=0,two=0;bool good=false;};
struct Table {
   int old,r,s;
   Faces f[16][16][16];
   unsigned short opts[16][256][16];
   unsigned short any[16][256];
   void prepare(int i,int j,int k){
      old=seq[i]*4;r=seq[j]*4;s=seq[k]*4;
      M p=M(15)<<old;
      M blockmask=p|(M(15)<<r)|(M(15)<<s);
      vector<M> clauses;
      for(auto u:cuts[wid])if(!(u&~blockmask))clauses.push_back(u);
      for(int x=0;x<16;x++)for(int y=0;y<16;y++)for(int z=0;z<16;z++){
         M h=(M(x)<<old)|(M(y)<<r)|(M(z)<<s);
         bool fail=false;
         for(M u:clauses)if(!(u&h)){fail=true;break;}
         if(fail)continue;
         if(dual(h,0,0)||!f[x][y][z].load(h,old,r,s))continue;
         auto &t=f[x][y][z];t.good=true;
         for(int p=0;p<3;p++){
             int block0=(p==0?old:p==1?r:s);
             int site0=(p==0?b[s]:p==1?b[old]:a[old]);
             load_demand(block0/4,site0,h,h&t.allow,t.dm[p]);
         }
         for(auto g:tri)if(!(g&~h))t.two|=t.hit&g,t.hit|=g;
         if(i<6&&k>=6){
           int ok=((t.hit&p)>>old)|((t.two&p)>>(old))*16;
           for(int m=ok;;m=(m-1)&ok){
              opts[x][m][y]|=1<<z;any[x][m]|=1<<y;
              if(!m)break;
           }
         }
      }
   }
};
Table T[10];
long long hist[30];
int flag=1;
void info(){
  for(int i=0;i<22;i++)cerr<<hist[i]<<" ";cerr<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
const Faces* current[10];
int loc[5][10],side[5][10];
const Demand& need(int i,int p){return current[loc[i][p]]->dm[side[i][p]];}
#include "lookup.h"
#include "usefilter.h"
void process(int *x,M E,M hit,M two){
  hist[1]++;
  unsigned short *opt[6],use[4]={65535,65535,65535,65535};
  // outer edges indexed 01,02,12,03,13,23
  for(int i=0;i<6;i++){
     int o=4*seq[i];
     int c=x[i];
     int lack=(c&~(two>>o))+16*(c&~(hit>>o));
     auto &u=T[4+i];
     int v=a[o];
     use[v]&=u.any[c][lack];if(!use[v])return;
     opt[i]=u.opts[c][lack];
  }
  hist[2]++;
  FOR(ai,use[0]){
     int aa=idx(ai);int yy=use[1]&opt[0][aa],zz=use[2]&opt[1][aa],ww=opt[3][aa];
     if(!yy||!zz||!ww)continue;
     FOR(bi,yy){
        int bb=idx(bi);auto cc=zz&opt[2][bb],dd=ww&opt[4][bb];
        if(!cc||!dd)continue;
        auto &F0=T[4].f[x[0]][aa][bb];
        FOR(ci,cc){
           int qq=idx(ci);auto rr=dd&opt[5][qq];if(!rr)continue;
           auto &F1=T[5].f[x[1]][aa][qq],&F2=T[6].f[x[2]][bb][qq];
           M h=F0.hit|F1.hit|F2.hit,t=F0.two|F1.two|F2.two|(F0.hit&F1.hit)|((F0.hit|F1.hit)&F2.hit);
           M e=E+(M(aa)<<12)+(M(bb)<<24)+(M(qq)<<32);
           FOR(di,rr){
              int d=idx(di);hist[3]++;
              auto &F3=T[7].f[x[3]][aa][d],&F4=T[8].f[x[4]][bb][d],&F5=T[9].f[x[5]][qq][d];
              M g=e+(M(d)<<36);
              M v=t|F3.two|F4.two|F5.two|(h&F3.hit)|((h|F3.hit)&F4.hit)|((h|F3.hit|F4.hit)&F5.hit);
              if((g&at[4]&~v)||pop(g)<14)continue;
              M allow=g,required=0;
              current[0]=&T[0].f[x[0]][x[1]][x[2]];
              current[1]=&T[1].f[x[0]][x[3]][x[4]];
              current[2]=&T[2].f[x[1]][x[3]][x[5]];
              current[3]=&T[3].f[x[2]][x[4]][x[5]];
              current[4]=&F0; current[5]=&F1; current[6]=&F2;
              current[7]=&F3; current[8]=&F4; current[9]=&F5;
              for(auto v:current){
                  allow&=v->allow;
                  if(v->requirement){
                     int b=v->opp;
                     if(v->requirement!=dir[b][(g>>(4*b))&15]){allow=0;break;}
                     required|=block[b]&g;
                  }
              }
              if(allow)finish(g,allow,required);
           }
        }
     }
  }
}
void recurse(int p,int *x,M E,M h,M t){
 if(p==6){process(x,E,h,t);return;}
 hist[0]++;
 int i=seq[p];
 for(int z=0;z<16;z++){
   x[p]=z;M a=h,b=t;bool ok=true;
   for(int j=0;j<4;j++)if(T[j].s==4*i){
      const auto &q=T[j].f[(E>>T[j].old)&15][(E>>T[j].r)&15][z];
      if(!q.good){ok=false;break;}
      b|=q.two|(a&q.hit);a|=q.hit;
   }
   if(ok)recurse(p+1,x,E+(M(z)<<(4*i)),a,b);
 }
}

void before(){
   tri.clear();quad.clear();init();setup();demand_init();
   // Independently prove the maximum number of wall edges allowed in each block.
   for(M g:block)for(M h=g;h;h=(h-1)&g)if(pop(h)>=3){
      for(M f=h;f;f=(f-1)&h)if(pop(h)+pop(f)>4)assert(dual(h,f,0));
   }
   memset(T,0,sizeof T);
   T[0].prepare(0,1,2);T[1].prepare(0,3,4);T[2].prepare(1,3,5);T[3].prepare(2,4,5);
   for(int i=0;i<6;i++)T[4+i].prepare(i,6+a[4*seq[i]],6+b[4*seq[i]]);
   for(int k=0;k<10;k++)for(int v=0;v<3;v++){
     auto &g=T[k];
     int p=(v==0?g.old:v==1?g.r:g.s)/4;
     int i=(v==0?b[g.s]:v==1?b[g.old]:a[g.old]);
     loc[i][p]=k;side[i][p]=v;
   }
}
int main(int argc,char**argv){
   assert(argc==3);readmaps();
   for(wid=atoi(argv[1]);wid<atoi(argv[2]);wid++){
      before();
      int x[6];recurse(0,x,0,0,0);
      cout.flush();assert(cout);
      cerr<<wid<<" "<<store.size()<<" ";info();
   }
   cerr<<"TOTAL "<<store.size()<<endl;
}
