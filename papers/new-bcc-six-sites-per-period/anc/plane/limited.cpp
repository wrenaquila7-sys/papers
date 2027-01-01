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
  int best=INT_MIN;string s;
  for(auto &q:perm){
    auto w=[&](int i,int j){auto [x,y]=p[q.p[idx[i][j]]];return m[x][y];};
    auto v=[&](int i,int j,int k){return d[part[mask(q.v[i],q.v[j],q.v[k])]];};
    if(w(0,1)!=4)continue;
    int val=0;
    for(int j=2;j<6;j++)for(int i=0;i<j;i++){
       int b=w(i,j);
       int z=b==1?14:b==2?3:b==3?0:4;
       if(i==0&&b!=1)z=0;
       for(int k=0;k<i;k++)if(w(k,i)+w(k,j)+b==11&&!v(k,i,j))z+=8;
       val+=z*(6-j)*(6-j);
    }
    if(val>best){
       best=val;s="";
       for(auto [i,j]:p)s+=char(48+w(i,j));
       for(int i=1;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)s+=char(48+v(i,j,k));
    }
  }
  assert(s.size()==25);
  if(s.substr(0,15).find('0')!=string::npos)stats[5][count4]++;
  cout<<s<<"\n";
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
 stats[0][count4]++;
 for(int i=0;i<6;i++)n[i]=accumulate(m[i],m[i]+6,0);
 for(int f=0;f<15;f++){
    auto [i,j]=p[f];int b=m[i][j];
    F[f]=n[i]+n[j]+2*b-20;
    rem[f]=min(F[f]-3*b,T-12-n[i]-n[j]+2*b);
    if(rem[f]<0)return;
    for(int h=f+1;h<15;h++){
       auto [k,l]=p[h];if(k==i||k==j||l==i||l==j)continue;
       if(min(b,m[k][l])<=1&&max(b,m[k][l])<=2)return;
    }
 }
 stats[1][count4]++;
 fill(lo,lo+10,0);fill(hi,hi+10,T-38);
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
    int a=m[i][j],b=m[j][k],c=m[i][k],v=a+b+c-5,z=part[mask(i,j,k)];
    hi[z]=min(hi[z],v);
    lo[z]=max(lo[z],v-min({a*b,b*c,a*c}));
    if(a==4&&b==4&&c==4)lo[z]=max(lo[z],3);
    if((a==4)+(b==4)+(c==4)>=2&&v!=6)lo[z]=max(lo[z],1);
    if(max({a,b,c})==4&&(min({a,b,c})==1||v==3))lo[z]=max(lo[z],1);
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
 run(0);
 for(int j=0;j<=15;j++)if(stats[0][j]){
    cerr<<"4 "<<j<<" count ";for(int h=0;h<6;h++)cerr<<stats[h][j]<<" ";cerr<<endl;
 }
}
