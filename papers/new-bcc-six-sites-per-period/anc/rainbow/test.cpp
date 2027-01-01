#include "core.cpp"
#include "partial.h"
struct Join{
   const Pattern &p;
   const Match &a,&b;
   int i,j,k;
   int q0,q1,target,size,needed;
   struct Entry {int x,q0,q1,r;};
   Entry F[72];
   int n=0,tot=0;
   Shape S;
   vector<Shape> choices;
   Join(const Pattern&p,int i,int j,const Match&a,const Match&b):p(p),a(a),b(b),i(i),j(j),k(9-i-j){
      q0=p.q(0,i,j);q1=p.q(1,i,j);target=p.ix(i,j);size=p.m(i,j);needed=p.r(k);
   }
   void init(){
      int v[72];int s=0;
      for(int u:b.v)for(int t:a.v)v[s++]=u-t;
      for(int u:b.w)for(int t:a.w)v[s++]=u-t;
      sort(v,v+s);
      for(int t=0;t<s;){
         int d=v[t];
         int y=0,z=0,r=0;
         for(int x:a.v)y+=b.v.contains(x+d);
         for(int x:a.w)z+=b.w.contains(x+d);
         if(y&&z){
            for(int u=0;u<a.q;u++)for(int h=0;h<b.q;h++)r+=a.a[u]==b.a[h]&&b.v[b.b[h]]-a.v[a.b[u]]==d;
         }
         F[n++]={d,y,z,r};tot+=r;
         t+=y+z;
      }
   }
   bool compatible(const Shape&g){
     stats[16]++;
     return filter(a,b,g,p.q(0,1,i),p.q(0,1,j),q0,q1,needed);
   }
   void rec(int start,int c0,int c1,int r){
      int left=size-S.n;
      if(left==0){
         if(c0>=q0&&c1>=q1&&r>=needed&&typ(S)==target&&compatible(S)){
            choices.push_back(S);
         }
         return;
      }
      if(n-start<left)return;
      int s0=c0,s1=c1,s2=r;
      for(int h=start;h<n;h++)s0+=F[h].q0,s1+=F[h].q1,s2+=F[h].r;
      if(s0<q0||s1<q1||s2<needed)return;
      for(int h=start;h+left<=n;h++){
        auto f=F[h];
        if(!addable(S,f.x))continue;
        S[S.n++]=f.x;
        rec(h+1,c0+f.q0,c1+f.q1,r+f.r);
        S.n--;
      }
   }
   void run(){
      init();if(tot<needed)return;rec(0,0,0,0);
   }
};
long long nhist[64][8];

void joined(const Pattern&p,int i,int j,const Match&a,const Match&b,vector<Shape>&t){
   if(!full(p.ix(0,i))&&!full(p.ix(1,j))&&!parallel(a.v,b.w))return;
   if(!full(p.ix(1,i))&&!full(p.ix(0,j))&&!parallel(a.w,b.v))return;
   Join z(p,i,j,a,b);z.init();stats[0]++;
   if(z.tot<z.needed)return;
   stats[1]++;
   z.rec(0,0,0,0);
   stats[2]+=z.choices.size();if(!z.choices.empty())stats[3]++;
   swap(t,z.choices);
}
void run(const Pattern&p){
   auto &A=mat(p,2),&B=mat(p,3),&C=mat(p,4);
   set<int>aa,bb;
   vector<tuple<int,int,vector<Shape>>> xy;
   for(int i=0;i<A.size();i++)if(canon(A[i]))for(int j=0;j<B.size();j++){
      vector<Shape> t;
      joined(p,2,3,A[i],B[j],t);
      if(!t.empty())xy.emplace_back(i,j,move(t)),aa.insert(i),bb.insert(j);
   }
   if(xy.empty())return;
   for(auto &c:C){
      vector<vector<Shape>> xz(A.size()),yz(B.size());
      bool any=false;
      for(int i:aa){joined(p,2,4,A[i],c,xz[i]);if(!xz[i].empty())any=true;}
      if(!any)continue;
      for(int j:bb)joined(p,3,4,B[j],c,yz[j]);
      for(const auto&[i,j,u]:xy)if(!xz[i].empty()&&!yz[j].empty()){
          stats[4]++;stats[5]+=(long long)u.size()*xz[i].size()*yz[j].size();
          for(const auto&xy:u)for(const auto&x:xz[i])for(const auto&y:yz[j]){
              Check chk{p,{U,A[i].v,B[j].v,c.v,A[i].w,B[j].w,c.w,xy,x,y}};
              chk.run();
          }
      }
   }
}
void report(){
  cout<<"search ";for(long long l:stats)cout<<l<<" ";cout<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
