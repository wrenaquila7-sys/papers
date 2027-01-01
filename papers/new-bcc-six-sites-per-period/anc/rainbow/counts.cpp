#include <bits/stdc++.h>
using namespace std;
int m[5][5],N[5],T,r[5],g[5][5],vec[10][5],p[10][2],cnt[11],hi=6;
long long hist[70][8],base[70][8],big[70][8],total;
bool check(){
 int k=0;
 for(int i=0;i<5;i++){
    N[i]=accumulate(m[i],m[i]+5,0);
    r[i]=T+4-2*N[i];
    if(r[i]<0)return false;
 }
 int nbad=0;
 for(auto [i,j]:p){
   int t=m[i][j],f=T-r[i]-r[j];
   if(!t){if(f)return false;}
   if(f<3*t)return false;
   for(int a=0;a<5;a++)if(a!=i&&a!=j){
     int u=m[i][a],v=m[j][a],q=(f-r[a])/2;
     if(q<0||q>min({u*v,u*t,v*t}))return false;
     if(q>f/2)return false;
     if(q>f-t)return false;
     if(!q&&t&&f<4*t)return false;
     if(a<j)continue;
     int x=min({u,v,t}),z=max({u,v,t}),y=u+v+t-x-z;
     if(u+v+t<5)return false;
     // basic sumset bound by chains
     int cap=0;
     for(int l=0;l<x;l++)cap+=min(z,x+y-2*l-1);
     if(cap<q)return false;
     // ranks at q>0 if collinear
     if(z<=3&&x+y+z<=6&&q>=2&&z<3)return false;
   }
 }
 return true;
}
void emit(){
 int maxk=0;
 for(auto [i,j]:p)maxk=max(maxk,m[i][j]);
 hist[T][maxk]++;
 if(!check())return;
 base[T][maxk]++;
 bool found=false;
 for(auto [i,j]:p)if(m[i][j]>=4){
   int q=0;
   for(auto [k,l]:p)if(k!=i&&l!=j&&k!=j&&l!=i)q=max(q,m[k][l]);
   if(q<=4)found=true;
 }
 if(found)big[T][maxk]++;
 for(auto [i,j]:p)cout<<m[i][j];cout<<'\n';
}
int perms[120][10],nv;
void rec(int i){
 if(i==10){if(T>=28)emit();return;}
 int a=p[i][0],b=p[i][1];
 int h=i?m[0][1]:hi;
 if(T+h*(10-i)<28)return;
 for(int k=h;k>=0;k--){
    m[a][b]=m[b][a]=k;
    bool good=true;
    for(int r=1;r<nv;r++){
       for(int t=0;t<=i;t++){
          int l=perms[r][t];if(l>i)break;
          int d=m[p[t][0]][p[t][1]]-m[p[l][0]][p[l][1]];
          if(d){if(d<0)good=false;break;}
       }
       if(!good)break;
    }
    if(good){T+=k;rec(i+1);T-=k;}
 }
}
int main(){
 int k=0,H[5][5]={};
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)p[k][0]=i,p[k][1]=j,H[i][j]=H[j][i]=k++;
 int a[]={0,1,2,3,4};
 do{
    for(int j=0;j<10;j++)perms[nv][j]=H[a[p[j][0]]][a[p[j][1]]];
    nv++;
 }while(next_permutation(a,a+5));
 T=-5;rec(0);
 for(int t=28;t<=55;t++){
   cerr<<t;
   for(int k=4;k<=6;k++) cerr<<"  "<<hist[t][k]<<"/"<<base[t][k]<<"/"<<big[t][k];
   cerr<<endl;
 }
}
