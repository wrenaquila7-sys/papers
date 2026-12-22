/* profiles.c: the rich-plane lemma (Lemma 6.12 and Appendix A.4 of the paper). Usage: profiles [kmin kmax], default 13 17.
   Enumeration of all k-subsets O of F_3^3 for kmin <= k <= kmax, their rich planes (affine planes of F_3^3 with >= 8 points
   of O), and per rich plane E: |O cap E|, the two parallel planes E_1, E_2 with O_r = O cap E_r, their sizes and
   collinearity, and for the 8-planes counted by X8 (below) the sums of non-collinear triples of O_r.
   Printed per k: the set of tuples (rho9, rho8, #NC9, #NC8, #X8) that occur (rho_9, rho_8, nu_9, nu_8, chi_8 in the paper),
   where NC means that both O_1 and O_2 have >= 3 points and are not contained in a line, and X8 counts the 8-planes with
   NC and |O_1|, |O_2| >= 4. Then the splits (|O_1|, |O_2|) of the NC 9-planes and of the 8-planes counted by X8.
   The paper uses only the tuples. The program also prints several other weighted maxima (W, Wt, P, X, Q, T, F, R, R2,
   R3), per-tuple values W, Wt, P, Q, the largest |S1 cap S2| and min(T1, T2) over the 8-planes counted by X8, argmax
   masks and two flags, which are not used in the paper.
   The tuples are stored in a table with rho9, #NC9 <= 3 and rho8, #NC8, #X8 <= 9. If a tuple does not fit this table, the
   program prints a message and stops with exit status 1 (this does not happen for 13 <= k <= 17).
   Points p = x + 3y + 9z. Collinear (distinct) triple <=> componentwise sum = 0 mod 3. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
typedef uint32_t u32;
static int X[27],Y[27],Z[27];
static u32 pl[39]; static int npl=0; static int cls[39]; /* parallel class id 0..12 */
static int addv(int a,int b){ int x=(X[a]+X[b])%3,y=(Y[a]+Y[b])%3,z=(Z[a]+Z[b])%3; return x+3*y+9*z; }
static int sum3(int a,int b,int c){ return addv(addv(a,b),c); }
/* sums of non-collinear triples of mask m, as a 27-bit mask of sum points (which lie in a linear plane), and the number of
   non-collinear triples in *cnt */
static u32 trisums(u32 m,int *cnt){ int pts[27],n=0; for(int p=0;p<27;p++) if(m>>p&1) pts[n++]=p;
  u32 s=0; int c=0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int k=j+1;k<n;k++){ int q=sum3(pts[i],pts[j],pts[k]); if(q!=0){ s|=1u<<q; c++; } }
  *cnt=c; return s; }
static int noncol(u32 m){ int n=__builtin_popcount(m); if(n>=4) return 1; if(n<=2) return 0;
  int pts[3],k=0; for(int p=0;p<27;p++) if(m>>p&1) pts[k++]=p; return sum3(pts[0],pts[1],pts[2])!=0; }
int main(int argc,char**argv){
  for(int p=0;p<27;p++){X[p]=p%3;Y[p]=(p/3)%3;Z[p]=p/9;}
  int nd=0; int dirs[13][3];
  for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){ if(!a&&!b&&!c) continue;
    /* normalise: first nonzero = 1 */
    int f = a?a:(b?b:c); if(f!=1) continue; dirs[nd][0]=a;dirs[nd][1]=b;dirs[nd][2]=c; nd++; }
  if(nd!=13){printf("bad nd %d\n",nd);return 1;}
  for(int d=0;d<13;d++) for(int t=0;t<3;t++){ u32 m=0; for(int p=0;p<27;p++) if((dirs[d][0]*X[p]+dirs[d][1]*Y[p]+dirs[d][2]*Z[p])%3==t) m|=1u<<p; pl[npl]=m; cls[npl]=d; npl++; }
  int kmin=13,kmax=17; if(argc>2){kmin=atoi(argv[1]);kmax=atoi(argv[2]);}
  for(int k=kmin;k<=kmax;k++){
    long long cnt=0; int bW=0,bWt=0,bP=0,bX=0,bQ=0,bR=0,bR2=0,bR3=0,bT=0,bF=0; u32 aW=0,aP=0,aQ=0;
    static long long profc[4][10]; memset(profc,0,sizeof(profc));
    /* profile flags: (rho9,rho8,#NC9,#NC8,#X8) where X8 = 8-planes with NC and both >= 4 */
    static char pf[4][10][4][10][10]; memset(pf,0,sizeof(pf)); static int pQ[4][10][4][10][10],pW[4][10][4][10][10],pWt[4][10][4][10][10],pP[4][10][4][10][10]; memset(pW,0,sizeof(pW)); memset(pQ,0,sizeof(pQ)); memset(pWt,0,sizeof(pWt)); memset(pP,0,sizeof(pP)); int mxS=0,mxT=0;
    static char splits9[10][10], splits8[10][10]; memset(splits9,0,sizeof(splits9)); memset(splits8,0,sizeof(splits8));
    long long flagW=0, flagP=0;
    u32 O=(1u<<k)-1;
    while(O < (1u<<27)){
      cnt++;
      int r9=0,r8=0,nc9=0,nc8=0,x8=0; int sW=0,sWt=0,sP=0,sX=0,sQ=0,sT=0,sF=0;
      for(int i=0;i<39;i++){ int in=__builtin_popcount(O&pl[i]); if(in<8) continue;
        u32 om[2]; int ix=0; for(int j=0;j<39;j++) if(cls[j]==cls[i] && j!=i) om[ix++]=O&pl[j];
        int o0=__builtin_popcount(om[0]), o1=__builtin_popcount(om[1]);
        int nc = noncol(om[0]) && noncol(om[1]);
        int b = k-in;
        if(in==9){ r9++; if(nc){ nc9++; splits9[o0<o1?o0:o1][o0<o1?o1:o0]=1; }
          int w = nc ? ((o0<=3||o1<=3)?9:99) : 4; if(w==99) flagW++;
          sW+=w; sWt+=w; sP+=w; sX+=w; sQ+=w; sT+=w; sF+=w;
        } else { r8++; if(nc) nc8++;
          int cross = nc && o0>=4 && o1>=4; if(cross){ x8++; splits8[o0<o1?o0:o1][o0<o1?o1:o0]=1; }
          int w8;
          if(cross){ int c0,c1; u32 s0=trisums(om[0],&c0), s1=trisums(om[1],&c1); int m=__builtin_popcount(s0&s1); if(m>8)m=8; if(m<2)m=0; /* crossing needs >= 2 matched sums */ w8 = m>3?m:3;
            int t=c0<c1?c0:c1; if(t>8)t=8; sWt+=(t>3?t:3); sQ+=(m>1?m:1); sT+=(m>4?m:4); sF+=(m>2?m:2); if(m>mxS)mxS=m; if(t>mxT)mxT=t; }
          else { w8=3; sWt+=3; sQ+=1; sT+=4; sF+=2; }
          sW+=w8;
          if(b<=9){ sP+=1; sX+=3; } else { sP+=99; sX+=99; flagP++; }
        }
      }
      if(sW>bW){bW=sW;aW=O;} if(sWt>bWt)bWt=sWt; if(sP>bP){bP=sP;aP=O;} if(sX>bX)bX=sX; if(sQ>bQ){bQ=sQ;aQ=O;} if(sT>bT)bT=sT; if(sF>bF)bF=sF;
      int R=4*r9+3*r8, R2=4*r9+r8, R3=4*r9+2*r8; if(R>bR)bR=R; if(R2>bR2)bR2=R2; if(R3>bR3)bR3=R3;
      if(!(r9<4&&r8<10&&nc9<4&&nc8<10&&x8<10)){ fprintf(stderr,"profiles: the tuple (%d,%d,%d,%d,%d) at k=%d does not fit the table of tuples, stopping\n",r9,r8,nc9,nc8,x8,k); exit(1); }
      { pf[r9][r8][nc9][nc8][x8]=1; if(sW>pW[r9][r8][nc9][nc8][x8])pW[r9][r8][nc9][nc8][x8]=sW; if(sWt>pWt[r9][r8][nc9][nc8][x8])pWt[r9][r8][nc9][nc8][x8]=sWt; if(sP>pP[r9][r8][nc9][nc8][x8])pP[r9][r8][nc9][nc8][x8]=sP; if(sQ>pQ[r9][r8][nc9][nc8][x8])pQ[r9][r8][nc9][nc8][x8]=sQ; }
      /* Gosper */
      u32 c=O&-O, r=O+c; O=(((r^O)>>2)/c)|r;
    }
    printf("k=%d T(trivial16)=%d -> 2k+T=%d  F(fpl8=13)=%d -> %d\n", k, bT, 2*k+bT, bF, 2*k+bF); printf("k=%d subsets=%lld  W=%d (2k+W=%d)  Wt=%d  P=%d (2k+P=%d)  X=%d  Q=%d  R=%d R2=%d R3=%d  flagW=%lld flagP=%lld\n",
      k,cnt,bW,2*k+bW,bWt,bP,2*k+bP,bX,bQ,bR,bR2,bR3,flagW,flagP);
    printf("  profiles (rho9,rho8,#NC9,#NC8,#X8):");
    for(int a=0;a<4;a++)for(int b=0;b<10;b++)for(int c=0;c<4;c++)for(int d=0;d<10;d++)for(int e=0;e<10;e++) if(pf[a][b][c][d][e]) printf("\n    (%d,%d,%d,%d,%d) W=%d Wt=%d P=%d Q=%d",a,b,c,d,e,pW[a][b][c][d][e],pWt[a][b][c][d][e],pP[a][b][c][d][e],pQ[a][b][c][d][e]);
    printf("\n  NC 9-plane splits:"); for(int a=0;a<10;a++)for(int b=0;b<10;b++) if(splits9[a][b]) printf(" (%d,%d)",a,b);
    printf("\n  crossing-possible 8-plane splits:"); for(int a=0;a<10;a++)for(int b=0;b<10;b++) if(splits8[a][b]) printf(" (%d,%d)",a,b);
    printf("\n  max|S1capS2| over crossing 8-planes=%d  max min(T1,T2)=%d",mxS,mxT); printf("\n  argmax W mask=%07x  argmax P mask=%07x argmax Q mask=%07x\n", aW, aP, aQ);
    fflush(stdout);
  }
  return 0; }
