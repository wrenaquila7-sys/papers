#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
using I=long long;
int m[6][6],p[15][2],ix[6][6],n[6],E,T;
struct Perm{int p[15],v[6],t[10];};
vector<Perm> perm;
vector<int> same;
int part[64],tri[10],lo[10],hi[10],extra[10],e[10],d[10],rem[15],F[15];
bool side[10],within[10][15];int need[10];
I stats[55][8];
int mask(int i,int j,int k){return (1<<i)+(1<<j)+(1<<k);}
int bestperm;
bool internal(int i,int j){return i/3==j/3;}
int reald(int i){return side[i]?d[i]-2:d[i];}
int ord[10],pos[11],neg[11],answer[10];
int required;
int mst(int i,int j){return 1<<ix[i][j];}
void emit(){
  for(int i=0;i<15;i++)if(!m[p[i][0]][p[i][1]]&&rem[i])return;
  for(int z:same)for(int i=0;i<10;i++){
      int j=perm[z].t[i];
      if(answer[j]<answer[i])return;
      if(answer[j]>answer[i])break;
  }
  int sides=0, R[6][6];
  for(int i=0;i<10;i++)sides+=side[i];
  for(int f=0;f<15;f++){
    auto [i,j]=p[f];int val=F[f];
    for(int t=0;t<10;t++)if(within[t][f])val-=reald(t);
    int b=m[i][j];if(!b&&val)return;
    R[i][j]=R[j][i]=val+T+8-2*n[i]-2*n[j];
    assert(R[i][j]>=0);
    if(b==3&&val<15)for(int k=0;k<6;k++)if(m[i][k]==4&&m[j][k]==4){
       int u=part[mask(i,j,k)];
       if(!side[u]&&d[u]==0)return;
    }
    if(b==3||b==4){
       int maxq=0;
       for(int k=0;k<6;k++)if(i!=k&&j!=k)maxq=max(maxq,b+m[i][k]+m[j][k]-5-reald(part[mask(i,j,k)]));
       if(maxq*2>val)return;
    }
  }
  // Each crossing row needs a neighbour on each side. Every additional
  // torus partition forces two monochromatic crossing pairs on each of
  // the two sides. In particular an all-one-side row is impossible.
  int need=0;
  for(int i=1;i<10;i++)if(side[i]){
     int h=tri[i];if(popcount((unsigned)(h&7))!=1)h=63-h;
     int x=countr_zero(unsigned(h&7)),y=countr_zero(unsigned(56&~h));
     need|=1<<(3*x+y-3);
     for(int l=0;l<3;l++)if(l!=x)for(int r=3;r<6;r++)if(r!=y&&R[l][r])return;
     if(R[(x+1)%3][(x+2)%3]<6||R[3+(y-2)%3][3+(y-1)%3]<6)return;
     int P=0,Q=0;
     for(int l=0;l<3;l++)if(l!=x)P+=R[l][y];
     for(int l=3;l<6;l++)if(l!=y)Q+=R[x][l];
     if(P<6||Q<6)return;
  }
  // Distinct such conditions cannot share a row or a column.
  for(int r:{7,56,448,73,146,292})if(popcount(unsigned(need&r))>=2)return;
  stats[T][3]++;
  stats[T][4]+=sides>1;
  int yes=required,no=0,all=0,grp[20],q4=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
     if(m[i][j]==4)all|=mst(i,j);
     for(int k=j+1;k<6;k++){
       int a=m[i][j],b=m[i][k],c=m[j][k],z=d[part[mask(i,j,k)]];
       int v=a+b+c-5-z,ac=(a==4)+(b==4)+(c==4);
       if(ac>0){
         int four=(a==4?mst(i,j):0)|(b==4?mst(i,k):0)|(c==4?mst(j,k):0);
         if(side[part[mask(i,j,k)]]){no|=four;continue;}
         if(v>=6)no|=four;
         if(ac==2&&v==5){
           if(a+b+c==10)yes|=four;
           else {assert(a+b+c==11);grp[q4++]=four;}
         }
         if(!z&& (min({a,b,c})==1||a+b+c==8))yes|=four;
       }
     }
  }
  assert(q4<=20);
  if((yes&no)||(yes&~all))return;
  int free=all&~(yes|no);
  for(int k=free;;k=(k-1)&free){
    int h=k|yes;
    if(h){
      bool ok=true;
      for(int i=0;i<q4;i++)if((grp[i]&h)&&(grp[i]&h)!=grp[i])ok=false;
      if(ok){
  auto &o=perm[bestperm];string s;
  for(auto [i,j]:p)s+=char(48+m[o.v[i]][o.v[j]]+(h>>ix[o.v[i]][o.v[j]]&1));
  for(int i=1;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
     int a=part[mask(o.v[i],o.v[j],o.v[k])];
     s+=char(answer[a]);
  }
  cout<<s<<'\n';}
    }
    if(!k)break;
  }
}
void visit(int i,int sum){
 if(i==10){if(!sum)emit();return;}
 if(sum<neg[i]||sum>pos[i])return;
 int t=ord[i];
 for(int u=0;u<=1;u++){
    if(!u&&t==0)continue;
    side[t]=u;
    int l=u?-2:lo[t],r=u?extra[t]-2:hi[t];
    l=max(l,sum-pos[i+1]);r=min(r,sum-neg[i+1]);
    for(int j=0;j<15;j++)if(within[t][j])r=min(r,rem[j]+need[t]);
    for(int h=l;h<=r;h++){
       d[t]=h+2*u;
       if(u&&(T<36+e[t]||T<32+2*e[t]-d[t]))continue;
       answer[t]=(u?'a':'0')+d[t];
       for(int j=0;j<15;j++)if(within[t][j])rem[j]-=h-need[t];
       visit(i+1,sum-h);
       for(int j=0;j<15;j++)if(within[t][j])rem[j]+=h-need[t];
    }
 }
}
void test(){
 T=E-6;if(T<36||T>39)return;
 stats[T][0]++;required=0;
 for(int i=0;i<6;i++)n[i]=accumulate(m[i],m[i]+6,0);
 for(int f=0;f<15;f++){
    auto [i,j]=p[f];int b=m[i][j];
    F[f]=n[i]+n[j]+2*b-20;
    rem[f]=min(F[f]-3*b,T-12-n[i]-n[j]+2*b);
    for(int h=f+1;h<15;h++){
       auto [k,l]=p[h];if(k==i||k==j||l==i||l==j)continue;
       if(min(b,m[k][l])<=1&&max(b,m[k][l])<=2){
            int r=63-(1<<i)-(1<<j)-(1<<k)-(1<<l);
            int a=countr_zero(unsigned(r)),c=countr_zero(unsigned(r&(r-1)));
            if(m[a][c]!=4)return;
            required|=mst(a,c);
       }
    }
 }
 stats[T][1]++;
 fill(lo,lo+10,0);fill(hi,hi+10,7);
 fill(extra,extra+10,3);fill(e,e+10,0);
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
    int a=m[i][j],b=m[j][k],c=m[i][k],v=a+b+c-5,z=part[mask(i,j,k)];
    hi[z]=min(hi[z],v);
    lo[z]=max(lo[z],v-min({a*b,b*c,a*c,6}));
    if(a==4&&b==4&&c==4)lo[z]=max(lo[z],3);


    if(min({a,b,c})<3)extra[z]=-1;
    extra[z]=min(extra[z],v-4);
    e[z]+=v-4;
 }
 // -2 is the minimum lambda at a torus partition.
 for(int a=0;a<10;a++){
    if(extra[a]<0&&lo[a]>hi[a])return;
    need[a]=extra[a]<0?lo[a]:-2;
    ord[a]=a;
    for(int j=0;j<15;j++)if(within[a][j]){
       rem[j]-=need[a];
    }
 }
 assert(tri[0]==7&&extra[0]>=0);
 for(int i=0;i<15;i++)if(rem[i]<0)return;
 sort(ord+1,ord+10,[](int a,int b){return need[a]<need[b];});
 for(int i=9;i>=0;i--){
    int a=ord[i];neg[i]=need[a]+neg[i+1];
    pos[i]=max(a?hi[a]:-4,extra[a]-2)+pos[i+1];
 }
 if(T-38<neg[0]||T-38>pos[0])return;
 stats[T][2]++;
 same.clear();
 int best=-100000;
 for(int z=0;z<perm.size();z++){
    auto &q=perm[z];bool ok=true;
    for(auto [i,j]:p)if(m[i][j]!=m[q.v[i]][q.v[j]]){ok=false;break;}
    if(ok&&z)same.push_back(z);
    int u=0;
    for(int j=3;j<6;j++)for(int i=0;i<3;i++){
       int a=m[q.v[i]][q.v[j]];
       if(!i&&!a)u-=10000;
       u+=(6-j)*(6-j)*(3-i)*(a==4?4:a==3?1:a==2?3:6);
    }
    if(u>best){best=u;bestperm=z;}
 }
 assert(best>=0);
 visit(0,T-38);
}
void run(int i){
 if(i==15){test();return;}
 if(E+(15-i)*4<42||E>45)return;
 auto [a,b]=p[i];
 for(int t=4;t>=(internal(a,b)?3:0);t--){
   m[a][b]=m[b][a]=t;bool ok=true;
   for(int j=1;j<perm.size();j++){
      for(int k=0;k<=i;k++){
         int z=perm[j].p[k];if(z>i)break;
         auto [x,y]=p[k];auto [q,r]=p[z];if(m[x][y]==m[q][r])continue;
         if(m[x][y]<m[q][r])ok=false;
         break;
      }
      if(!ok)break;
   }
   if(ok){E+=t;run(i+1);E-=t;}
 }
}
int main(){
 int l=0;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)p[l][0]=i,p[l][1]=j,ix[i][j]=ix[j][i]=l++;
 l=0;for(int q=0;q<32;q++)if(popcount((unsigned)q)==3)tri[l]=q,part[q]=part[63-q]=l++;
 for(int i=0;i<10;i++)for(int j=0;j<15;j++)within[i][j]=!(((tri[i]>>p[j][0])^(tri[i]>>p[j][1]))&1);
 int s[]={0,1,2,3,4,5};
 do{
    if(s[0]/3!=s[1]/3||s[0]/3!=s[2]/3)continue;
    Perm q;copy(s,s+6,q.v);
    for(int j=0;j<15;j++)q.p[j]=ix[s[p[j][0]]][s[p[j][1]]];
    for(int i=0;i<10;i++){
       int v=0;for(int h=0;h<6;h++)if(tri[i]>>h&1)v+=1<<s[h];
       q.t[i]=part[v];
    }
    perm.push_back(q);
 }while(next_permutation(s,s+6));
 assert(perm.size()==72);
 ios::sync_with_stdio(false);run(0);
 for(int t=36;t<=39;t++)if(stats[t][0]){
    cerr<<t<<" count ";for(int h=0;h<5;h++)cerr<<stats[t][h]<<" ";cerr<<endl;
 }
}
