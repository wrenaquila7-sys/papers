#include "../six/match.cpp"
#include "enhanced.h"
int cls[20]={};
int num[9][9][10],configs[9][9][10];
struct Sym{
 V o,x0,y0,z0;
 V app(V v)const{return x(v)*x0+y(v)*y0+z(v)*z0;}
 Shape apply(Shape t)const{for(int&v:t)v=app(v);sort(t.begin(),t.end());return t;}
};
vector<Sym> syms;
int main(){
 anchor=big=4;
 gen();
 for(int o:U)for(int a:U)for(int b:U)for(int c:U){
    Sym s{o,a-o,b-o,c-o};
    if(abs(det(s.x0,s.y0,s.z0))==1&&s.apply(U)+o==U)syms.push_back(s);
 }
 assert(syms.size()==24);
 for(int i=1;i<8;i++)for(int j=1;j<=i;j++){
    if(shapes[i].empty()||shapes[j].empty())continue;
    for(auto v:shapes[i])for(auto w:shapes[j]){
       int l[100],n=0;
       for(int y:v)for(int x:w)for(int u:U)l[n++]=y-u-x;
       sort(l,l+n);
       for(int k=0;k<n;){int zz=k+1;while(zz<n&&l[zz]==l[k])zz++;
         int h=zz-k;
         assert(h<=16);
         auto r=Match(v,w+l[k]);k=zz;
         if(h<5)continue;
         bool keep=true;
         for(auto &s:syms)for(int inv=0;inv<=(i==j);inv++){
            Shape a=s.apply(inv?r.w.neg():r.v),b=s.apply(inv?r.v.neg():r.w);
            b=b-s.o-a[0];a=a.norm();
            if(tie(a,b)<tie(r.v,r.w)){keep=false;break;}
         }
         if(!keep)continue;
         assert(h==r.q&&h<=16);
         auto g=r.graph();
         cls[0]++;if(g.bad())continue;cls[1]++;
         for(int mask=0;mask<1<<h;mask++)if(popcount(unsigned(mask))==5){
            Graph p=g;
            vector<int> out;
            for(int z=0;z<h;z++)if(mask>>z&1){
               p.face(r.a[z],4+r.b[z],4+r.v.n+r.c[z]);
               out.push_back(100*r.a[z]+10*r.b[z]+r.c[z]);
            }
            cls[2]++;if(p.bad(60))continue;cls[3]++;
            if(Extended(p).extra(800))continue;cls[4]++;
            assert(v.n<4||w.n<4);
            cout<<i<<" "<<j<<" "<<r.v<<" "<<r.w<<" ";
            for(auto u:out)cout<<u<<" ";cout<<endl;
         }
       }
    }
 }
 
 cout<<"counts ";for(int i=0;i<=4;i++)cout<<cls[i]<<" ";cout<<endl;
}
