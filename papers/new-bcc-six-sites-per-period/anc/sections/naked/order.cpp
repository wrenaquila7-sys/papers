#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
int m[6][6],p[15][2],idx[6][6],n[6],E,T;
struct Perm{int p[15],v[6];};vector<Perm> perm;
long long stats[6][16];
int count4;
int part[64],tri[10],lo[10],hi[10],d[10],rem[15],F[15];
vector<int> same;
int mask(int i,int j,int k){return (1<<i)+(1<<j)+(1<<k);}
bool inward(int h,int i,int j){return !(((tri[h]>>i)^(tri[h]>>j))&1);}
int required;
long long nn[16][16];
int mst(int i,int j){return 1<<idx[i][j];}
void finaltest(){
  for(int i=0;i<15;i++)if(!m[p[i][0]][p[i][1]]&&rem[i])return;
  for(int z:same)for(int i=0;i<10;i++){
      int b=0;for(int j=0;j<6;j++)if(tri[i]>>j&1)b+=1<<perm[z].v[j];
      if(d[part[b]]<d[i])return;
      if(d[part[b]]>d[i])break;
  }
  stats[3][count4]++;
  for(int f=0;f<15;f++){
    auto [i,j]=p[f];int val=F[f];
    for(int t=0;t<10;t++)if(inward(t,i,j))val-=d[t];
    int b=m[i][j];if(!b&&val)return;
    if(b==3&&val<15)for(int k=0;k<6;k++)if(m[i][k]==4&&m[j][k]==4&&!d[part[mask(i,j,k)]])return;
  }
  stats[4][count4]++;
  int yes=required,no=0,all=0,grp[20],q4=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
     if(m[i][j]==4)all|=mst(i,j);
     for(int k=j+1;k<6;k++){
       int a=m[i][j],b=m[i][k],c=m[j][k],z=d[part[mask(i,j,k)]];
       int v=a+b+c-5-z,ac=(a==4)+(b==4)+(c==4);
       if(ac>0){
         int four=(a==4?mst(i,j):0)|(b==4?mst(i,k):0)|(c==4?mst(j,k):0);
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
          nn[count4][popcount(unsigned(h))]++;
          string s;
          for(int i=0;i<15;i++)s+=char(48+m[p[i][0]][p[i][1]]+(h>>i&1));
          for(int i=1;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)
             s+=char(48+d[part[mask(i,j,k)]]);
          cout<<s<<'\n';
      }
    }
    if(!k)break;
  }
}
void visit(int i,int sum){
 if(i==10){if(!sum)finaltest();return;}
 int t=min(hi[i],sum);
 for(int j=0;j<15;j++)if(inward(i,p[j][0],p[j][1]))t=min(t,rem[j]);
 for(int z=lo[i];z<=t;z++){
    d[i]=z;
    for(int j=0;j<15;j++)if(inward(i,p[j][0],p[j][1]))rem[j]-=z;
    visit(i+1,sum-z);
    for(int j=0;j<15;j++)if(inward(i,p[j][0],p[j][1]))rem[j]+=z;
 }
}
void test(){
 if(count4<2)return;
 stats[0][count4]++;required=0;
 for(int i=0;i<6;i++)n[i]=accumulate(m[i],m[i]+6,0);
 for(int f=0;f<15;f++){
    auto [i,j]=p[f];int b=m[i][j];
    F[f]=n[i]+n[j]+2*b-20;
    rem[f]=min(F[f]-3*b,T-12-n[i]-n[j]+2*b);
    if(rem[f]<0)return;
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
 stats[1][count4]++;
 fill(lo,lo+10,0);fill(hi,hi+10,T-38);
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
    int a=m[i][j],b=m[j][k],c=m[i][k],v=a+b+c-5,z=part[mask(i,j,k)];
    hi[z]=min(hi[z],v);
    lo[z]=max(lo[z],v-min({a*b,b*c,a*c}));
    if(a==4&&b==4&&c==4)lo[z]=max(lo[z],3);


    if(hi[z]<lo[z])return;
 }
 if(accumulate(lo,lo+10,0)>T-38)return;
 stats[2][count4]++;
 same.clear();
 for(int z=1;z<perm.size();z++){
    bool ok=true;
    for(auto [i,j]:p)if(m[i][j]!=m[perm[z].v[i]][perm[z].v[j]]){ok=false;break;}
    if(ok)same.push_back(z);
 }
 visit(0,T-38);
}
void run(int i){
 if(i==15){if(E==T+6)test();return;}
 if(E+(15-i)*4<T+6)return;
 auto [a,b]=p[i];
 for(int t=min(4,T+6-E);t>=0;t--){
   if(t==4&&T<41){
      bool bad=false;
      for(int j=0;j<a;j++)if(m[j][a]==4&&m[j][b]==4){bad=true;break;}
      if(bad)continue;
   }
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
   if(ok){E+=t;count4+=t==4;run(i+1);count4-=t==4;E-=t;}
 }
}
int main(int argc,char**argv){
 assert(argc==2);T=atoi(argv[1]);assert(T>=38&&T<=54);
 int l=0;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)p[l][0]=i,p[l][1]=j,idx[i][j]=idx[j][i]=l++;
 l=0;for(int q=0;q<32;q++)if(popcount((unsigned)q)==3)tri[l]=q,part[q]=part[63-q]=l++;
 int s[]={0,1,2,3,4,5};
 do{
    Perm q;
    copy(s,s+6,q.v);
    for(int j=0;j<15;j++)q.p[j]=idx[s[p[j][0]]][s[p[j][1]]];
    perm.push_back(q);
 }while(next_permutation(s,s+6));
 ios::sync_with_stdio(false);run(0);
 for(int j=0;j<=15;j++)if(stats[0][j]){
    cerr<<"4 "<<j<<" count ";for(int h=0;h<6;h++)cerr<<stats[h][j]<<" ";cerr<<" : ";for(int k=1;k<=j;k++)cerr<<nn[j][k]<<" ";cerr<<endl;
 }
}
