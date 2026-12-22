/* classes.c: the first program for Proposition 9.1 of the note "Discrete monotonicity of residue counts: failure from
   rank four, and the moduli 2 and 3 in rank three" (the second is colour.c).
   G = F_3^3 (27 points, 117 lines), a point (x,y,z) is the bit x + 3y + 9z. A set C (subset of G, |C| <= 8) is
   "admissible" at level (li, lip) if
     li  = 1:  #{lines inside C} >= |C| - 4                     (hypothesis (iii)),
     lip = 1:  #{points of C on a line inside C} >= 2|C| - 8    (hypothesis (iv)).
   A configuration is a triple (C1, C2, C3) of admissible sets with no c1 + c2 + c3 = 0, ci in Ci (hypothesis (i), which
   excludes a point in all three sets and a line with one point in each set).
   Claim checked: no configuration has |C1 u C2 u C3| >= t.
   Method: order |C1| >= |C2| >= |C3| (the three sets are interchangeable). C1 runs over one representative of each orbit
   of the affine group AGL(3,3) on admissible sets with at least ceil(t/3) elements (all 303264 images of a representative
   are marked), C2 over all admissible sets with |C2| <= |C1| and |C1| + 2|C2| >= t. Then C3 lies in W = G \ -(C1 + C2),
   and all subsets of W with at most |C2| elements and at least t - |C1 u C2| elements outside C1 u C2 are tested against
   a bitmap of all admissible sets.
   usage: classes t li lip [verbose]     prints the number of configurations, ordered by size, with at least t points in
   the union (0 means the claim holds). Build: gcc -O2 -o classes classes.c
     classes 19 1 1    Proposition 9.1: C1-orbits=8 pairs=1892124 ... : 0
     classes 20 1 0 and classes 19 1 0    0 and 16: under (i), (ii), (iii) the largest union has 19 points
     classes 22 0 0 and classes 21 0 0    0 and 3: under (i), (ii) the largest union has 21 points
     classes 18 1 1    31431: unions of 18 points occur under (i)-(iv) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t u32;
static u32 lines[117]; static int nlines=0;
static u32 shiftmask(u32 m,int t){ /* m + t */
  u32 r=0; for(int c=0;c<27;c++) if(m>>c&1){ int x=c%3,y=(c/3)%3,z=c/9; int tx=t%3,ty=(t/3)%3,tz=t/9;
    int d=((x+tx)%3)+3*((y+ty)%3)+9*((z+tz)%3); r|=1u<<d;} return r; }
static int neg[27];
static unsigned char *adm; /* bitmap over 2^27 masks */
static int LI,LIP;
static int admissible(u32 m){
  int n=__builtin_popcount(m); if(n>8) return 0;
  int M=0; u32 P=0; for(int i=0;i<nlines;i++) if((m&lines[i])==lines[i]){M++;P|=lines[i];}
  if(LI && M<n-4) return 0;
  if(LIP && __builtin_popcount(P)<2*n-8) return 0;
  return 1; }
static u32 *lst[9]; static long cnt[9];
/* AGL(3,3) as permutations of the 27 points */
static unsigned char (*perm)[27]; static long nperm=0;
static void gengroup(void){
  perm=malloc(sizeof(unsigned char[27])*400000);
  for(int code=0;code<19683;code++){ int a[9],c=code; for(int i=0;i<9;i++){a[i]=c%3;c/=3;}
    int det=a[0]*(a[4]*a[8]-a[5]*a[7])-a[1]*(a[3]*a[8]-a[5]*a[6])+a[2]*(a[3]*a[7]-a[4]*a[6]);
    det=((det%3)+3)%3; if(det==0) continue;
    for(int t=0;t<27;t++){ int tx=t%3,ty=(t/3)%3,tz=t/9;
      for(int p=0;p<27;p++){ int x=p%3,y=(p/3)%3,z=p/9;
        int X=(a[0]*x+a[1]*y+a[2]*z+tx)%3,Y=(a[3]*x+a[4]*y+a[5]*z+ty)%3,Z=(a[6]*x+a[7]*y+a[8]*z+tz)%3;
        perm[nperm][p]=X+3*Y+9*Z; }
      nperm++; } } }
static unsigned char *vis;
static u32 applyperm(u32 m,long g){ u32 r=0; while(m){int c=__builtin_ctz(m); m&=m-1; r|=1u<<perm[g][c];} return r; }
static void gen(int size){ /* all subsets of given size, keep admissible */
  long cap=1024,k=0; u32 *a=malloc(cap*sizeof(u32));
  int idx[8]; for(int i=0;i<size;i++) idx[i]=i;
  while(1){ u32 m=0; for(int i=0;i<size;i++) m|=1u<<idx[i];
    if(admissible(m)){ adm[m>>3]|=1<<(m&7); if(k==cap){cap*=2;a=realloc(a,cap*sizeof(u32));} a[k++]=m; }
    int i=size-1; while(i>=0 && idx[i]==27-size+i) i--; if(i<0) break; idx[i]++; for(int j=i+1;j<size;j++) idx[j]=idx[j-1]+1; }
  lst[size]=a; cnt[size]=k; }
static int isadm(u32 m){ return adm[m>>3]>>(m&7)&1; }
/* search subsets of W (list wp[0..nw-1]) of size <= maxs that are admissible with >= need points outside U */
static long found; static u32 U; static int maxs,need; static int wp[27],nw; static int newsuffix[28];
static void rec(int i,u32 cur,int size,int newc){
  if(newc>=need && size>=1 && isadm(cur)) found++;
  if(size==maxs) return;
  for(int j=i;j<nw;j++){
    if(newc+newsuffix[j]<need) break;            /* not enough new points left */
    int isnew=!(U>>wp[j]&1);
    rec(j+1,cur|1u<<wp[j],size+1,newc+isnew); } }
int main(int argc,char**argv){
  int t=atoi(argv[1]); LI=atoi(argv[2]); LIP=atoi(argv[3]); int verbose=argc>4;
  /* lines: {a, a+d, a+2d} */
  for(int a=0;a<27;a++) for(int d=1;d<27;d++){ int x=a%3,y=(a/3)%3,z=a/9,dx=d%3,dy=(d/3)%3,dz=d/9;
    int b=((x+dx)%3)+3*((y+dy)%3)+9*((z+dz)%3), c=((x+2*dx)%3)+3*((y+2*dy)%3)+9*((z+2*dz)%3);
    u32 m=(1u<<a)|(1u<<b)|(1u<<c); int dup=0; for(int i=0;i<nlines;i++) if(lines[i]==m){dup=1;break;} if(!dup) lines[nlines++]=m; }
  if(nlines!=117){printf("line count %d\n",nlines);return 1;}
  for(int c=0;c<27;c++){ int x=c%3,y=(c/3)%3,z=c/9; neg[c]=((3-x)%3)+3*((3-y)%3)+9*((3-z)%3); }
  adm=calloc(1u<<24,1); adm[0]|=1; /* empty set admissible */
  for(int s=1;s<=8;s++){ gen(s); if(verbose) printf("admissible sets of size %d: %ld\n",s,cnt[s]); }
  gengroup(); if(nperm!=303264){printf("group order %ld\n",nperm);return 1;}
  vis=calloc(1u<<24,1);
  long total=0, pairs=0, pairs_alive=0, orbits=0;
  int s1min=(t+2)/3;
  for(int s1=8;s1>=s1min;s1--) for(long i1=0;i1<cnt[s1];i1++){
    u32 C1=lst[s1][i1];
    if(vis[C1>>3]>>(C1&7)&1) continue;            /* an image of an earlier C1 under AGL(3,3) */
    orbits++; for(long g=0;g<nperm;g++){ u32 im=applyperm(C1,g); vis[im>>3]|=1<<(im&7); }
    u32 sh[27]; for(int tt=0;tt<27;tt++) sh[tt]=shiftmask(C1,tt);
    for(int s2=s1;s2>=1 && 2*s2>=t-s1;s2--) for(long i2=0;i2<cnt[s2];i2++){
      u32 C2=lst[s2][i2]; if(s2==s1 && C2<C1) ; /* keep all: ordered by size only */
      pairs++;
      u32 S=0,m=C2; while(m){int c=__builtin_ctz(m); m&=m-1; S|=sh[c];}
      u32 F=0; m=S; while(m){int c=__builtin_ctz(m); m&=m-1; F|=1u<<neg[c];}
      u32 W=(~F)&((1u<<27)-1); U=C1|C2; int nu=__builtin_popcount(U);
      need=t-nu; if(need<=0){ /* C3 may be empty or anything, count as found */ found=1; total+=1; continue; }
      if(__builtin_popcount(W&~U)<need) continue;
      pairs_alive++;
      nw=0; m=W; while(m){ wp[nw++]=__builtin_ctz(m); m&=m-1; }
      newsuffix[nw]=0; for(int j=nw-1;j>=0;j--) newsuffix[j]=newsuffix[j+1]+!(U>>wp[j]&1);
      maxs=s2; found=0; rec(0,0,0,0);
      if(found){ total+=found; if(verbose && total<=3) printf("example: C1=%07x C2=%07x (|U|=%d) W=%07x found=%ld\n",C1,C2,nu,W,found); } } }
  printf("t=%d li=%d lip=%d : C1-orbits=%ld pairs=%ld alive=%ld configurations (ordered by size) with >= t points: %ld\n",t,LI,LIP,orbits,pairs,pairs_alive,total);
  return 0; }
