#pragma once
namespace LinkVolume38{
Z visits=0,changes=0,cuts=0;
bool trial(const Box& b, Cost& c){
  if(c.V.l>=Q/6||b.width>Q/16)return true;
  Z V=c.V.l;
  ++visits;
  for(int i=0;i<6;i++){
     if(b.r[i]<=low||b.l[i]>=high)continue;
     I s(b.l[i],b.r[i]),p[2];
     for(int k=0;k<2;k++){
        int x=adj[i][2*k],y=adj[i][2*k+1];
        p[k]=phase(I(b.l[x],b.r[x]),I(b.l[y],b.r[y]),s);
     }
     Z L=max(p[0].l-p[1].r,p[1].l-p[0].r);
     Z H=max(180*Q-p[0].r-p[1].r,p[0].l+p[1].l-180*Q);
     Z m=min(L,H);
     if(m<Q/10000)continue;
     assert(m<=90*Q);
     Z den=radial(b,i);assert(den>0);
     V=max(V,fm(sinlo(m),den));
     if(V>c.V.r){++cuts;return false;}
  }
  // This lower bound is conditional on radius feasibility. It must never enable the full-box derivative test.
  V=min(V,Q/6-1);
  if(V>c.V.l)++changes,c.V.l=V;
  return true;
}
}
