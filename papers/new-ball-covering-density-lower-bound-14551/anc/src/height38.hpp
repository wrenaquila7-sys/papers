#pragma once
namespace Height38 {
static_assert(Domain38::sep==490 && (Domain38::threshold==479||Domain38::threshold==484));
Z calls=0,improved=0,cut=0;
inline Z faceMin(const Box&b,int v) {
  // The edges opposite the three edges from v form the strong face.
  Z loA=3*Q/4;
  int e[3]={inc[v][0]^1,inc[v][1]^1,inc[v][2]^1};
  Z lower=0;
  for(int a=0;a<3;a++) {
     int k=e[a],i=e[(a+1)%3],j=e[(a+2)%3];
     Z z=b.l[k],p=i^1,r=j^1;
     if(10*z<11*Q||z>84*step||b.r[p]+b.r[r]>z)continue;
     Z x=max(b.l[i],loA),y=max(b.l[j],loA);
     if(x>high||y>high)continue;
     Z w=(b.l[p]+b.l[r])/2;
     Z sep=Q*49/100;
     if(w<sep)continue;
     Z u=min(Q/2,w-ceilq(W(w-sep)*(w-sep),z));
     if(u<sep)continue;
     I A=one(x),B=one(y),C=one(z);
     I L=4*A*B-sq(A+B-C);
     if(L.l<=0)continue;
     I S=one(u),q=hi(rat(Domain38::threshold,1000));
     I Ztop=one(min(b.r[k],high));
     Z qmax=(Ztop/(2+(A+B-Ztop)/root(A*B))).r;
     q=one(clamp(qmax,rat(479,1000).r,q.r));
     I R=sq(q)/(4*q-C);
     if(R.l>3*Q/8)return inf;
     I da=rat(3,2)-C,d=root(positive(rat(3,8)-R))*(C-2*S);
     I c=(S-q)*(C*(S+q)-4*S*q)/(4*q-C);
     if(c.l<=0)continue;
     I h=c/(d+root(sq(d)+da*c));
     lower=max(lower,part(root(L)*h,2).l);
  }
  return lower;
}
inline Z apply(const Box&b,const Cost&c,unsigned&m,Z vmin) {
   ++calls;
   unsigned a=0;
   for(unsigned j=m&~1u;j;j&=j-1)a|=countr_zero(j);
   Z v[4]{};
   for(int i=0;i<4;i++)if(a>>i&1)v[i]=faceMin(b,i);
   Z all=inf;
   for(unsigned j=m&~1u;j;j&=j-1){
      int mask=countr_zero(j);
      Z q=max(vmin,c.V.l);
      for(int i=0;i<4;i++)if(mask>>i&1)q=max(q,v[i]);
      if(q>c.V.r)m&=~(1u<<mask);
      else all=min(all,q);
   }
   if(all==inf){++cut;return vmin;}
   if(all>max(vmin,c.V.l))++improved;
   return all;
}
}
