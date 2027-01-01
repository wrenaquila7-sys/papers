#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error require assertions
#endif
#include "areas.h"
#include "tangents.h"
using I=long long;
struct Box{int a[6],b[6];};
constexpr int scale=1000;
struct Plane {
    int lo,hi;
    long long count=0,bad=0,limit=10000000;
    I area;
    vector<pair<int,int>> samples;
    static I cell(int *r,int m,const I*f){
        I bound=0;
        int n[6]={3,3,3,3,3,3};I delta[6];
        for(int i=0;i<m;i++){
          bound+=f[3]*r[i];delta[i]=(f[4]-f[3])*r[i];
        }
        for(int j=0;j<3*m;j++){
           int i=0;
           for(int l=1;l<m;l++)if(delta[l]>delta[i])i=l;
           bound+=delta[i];
           if(++n[i]<21)delta[i]=(f[n[i]+1]-f[n[i]])*r[i];
           else delta[i]=0;
        }
        return bound;
    }
    I maxarea(int *r,int m)const{
        if(m<2)return 0;
        I bound=0;
        if(m==2){
            int a=min(r[0],r[1]),b=max(r[0],r[1]);
            bound=1LL<<60;
            for(I j:{28,32,36,40,46,54,66}){
               I x=1000*j*a+(400000*j*b)/(j*j-400);
               bound=min(bound,x);
            }
            return min(bound,f[6]*I(a+b));
        }
        bound=cell(r,m,f);
        if(bound<area||*min_element(r,r+m)>scale*scale/10)return bound;
        sort(r,r+m,greater<int>());
        auto root=[](I n){ I a=1+(I)sqrt(double(n));assert(a*a>=n);return a; };
        for(int k=m-1;k>=1;k--){
           if(r[k]>scale*scale/10)break;
           int R=accumulate(r+k,r+m,0);
           I L=root(r[k]);
           for(I z:{750,600,900,680,820,530,1010,450,1100}){
               I price=z*scale*scale;
               I delta=root(20000*z)*L*scale;
               if(delta>2*price)continue;
               I v=price*6*k+delta*3*(m-k)+31416LL*R;
               for(int j=0;j<k;j++){
                   int a=0,b=size(tangent);
                   while(a+1<b){
                      int t=(a+b)/2;
                      if(tangent[t][0]*r[j]<=10*price)a=t;
                      else b=t;
                   }
                   v+=tangent[a][1]*r[j];
               }
               if(v<area)return v;
           }
        }
        return bound;
    }
    I get(const Box &x,int side,int y)const{
        int r[6],n=0;
        for(int i=0;i<6;i++){
            int d=side==(i==5)?max({0,x.a[i]-y,y-x.b[i]}):max(0,lo-max(x.b[i]-y,y-x.a[i]));
            if(d<scale)r[n++]=scale*scale-d*d;
        }
        return maxarea(r,n);
    }
    I enddisk(const Box &x,int j,int s)const{
        int r[6],n=0;
        for(int i=0;i<6;i++)if(i!=j){
            int a=x.a[i]-x.b[j], b=x.b[i]-x.a[j];
            if(i!=5&&j!=5){if(i>j)a=max(a,0);else b=min(b,0);}
            a-=s*scale;b-=s*scale;
            int d=scale;
            for(int h=-2;h<=2;h++){
                int q=2*h+(i==5)-(j==5);
                int m=a+min(q*lo,q*hi),u=b+max(q*lo,q*hi);
                d=min(d,max({m,-u,0}));
            }
            if(d<scale)r[n++]=scale*scale-d*d;
        }
        return maxarea(r,n);
    }
    bool check(Box x){
       if(++count>limit)return false;
       x.b[4]=min(x.b[4],-x.a[0]);x.a[4]=max({x.a[4],-x.b[0],lo-scale});
       x.a[0]=-x.b[4];x.b[0]=-x.a[4];
       for(int i=1;i<5;i++)x.a[i]=max(x.a[i],x.a[i-1]);
       for(int i=3;i>=0;i--)x.b[i]=min(x.b[i],x.b[i+1]);
       int k=0,w=-1;
       for(int i=0;i<6;i++){
          if(x.b[i]<x.a[i])return true;
          if(x.b[i]-x.a[i]>w)k=i,w=x.b[i]-x.a[i];
       }
       for(auto [i,y]:samples)if(get(x,i,y)<area)return true;
       for(int j=0;j<6;j++)for(int s:{1,-1})if(enddisk(x,j,s)<area)return true;
       if(!w){
          bad++;if(bad<=1){for(int i=0;i<6;i++)cerr<<x.a[i]<<" ";cerr<<area<<endl;}return false;
       }
       Box l=x,h=x;
       l.b[k]=h.a[k]=x.a[k]+(w+1)/2;
       if(w==1){ for(int i=0;i<6;i++)cerr<<x.a[i]<<" ";cerr<<area<<endl;return false;}
       if(w==2){
         if(!check(l))return false;
         return check(h);
       }
       return check(l)&&check(h);
    }
    bool solve(int a,int b){
       assert(a>scale*3/2&&b<=scale*2&&b>a);
       lo=a;hi=b;
       area=171730LL*scale*scale*scale/(2*hi);
       for(int d:{0,2*scale-a,scale/3,scale/2}){
          for(int c:{d,-d})for(int t:{1,0})samples.push_back({t,c});
       }
       
       Box x;
       fill_n(x.a,5,-scale);x.a[5]=0;fill_n(x.b,6,scale);
       return check(x);
    }
};
int main(int argc,char**argv){
   assert(argc==4);
   assert(17173LL*17173*125<36LL*1024*1000000);
   for(int i=atoi(argv[1]);i<atoi(argv[2]);i+=atoi(argv[3])){
      Plane p;
      bool good=p.solve(i,i+atoi(argv[3]));
      cout<<2*i<<" "<<good<<" "<<p.count<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
      assert(good);
   }
}
