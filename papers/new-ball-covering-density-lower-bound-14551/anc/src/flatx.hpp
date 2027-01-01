#pragma once
// Tight lower tangents for a single external B vertex at number 3.
// Units are solid angle divided by 6 vol.  All charges below are II.
namespace FlatX38 {
Z attempts=0,pass=0;
struct PhiTangent : Tangent{
 bool init(const Box&b,I adjust){
  Vec s;for(int i=0;i<6;i++)s[i]=one(b.x[i]);
  I D;
  for(int j=0;;j++){
   D=volume2(s);
   if(D.l>=Q/32768&&(4*s[0]*s[2]-sq(s[0]+s[2]-s[5])).l>0)break;
   if(j==10)return false;
   int den=1<<(10-j);
   for(int i=0;i<6;i++)s[i]=one((b.x[i]*(den-1)+Q)/den);
  }
  I v=root(D),G=0,H=0;
  g.fill(0);
  for(int p=0;p<4;p++){
   const auto &m=inc[p];
   I w=(p==3)?1+adjust:one(Q);
   assert(w.l>0);
   I z=root(s[m[0]]*s[m[1]]*s[m[2]]);
   Vec u{};
   for(int i:m)u[i]=z/(2*s[i]);
   for(int j=0;j<3;j++){
    int i=m[j],k=m[(j+1)%3],l=m[(j+2)%3];
    I a=s[k]+s[l]-s[i^1],b=part(root(s[i]),2);
    z=z+a*b;u[i]=u[i]+a/(4*root(s[i]));u[i^1]=u[i^1]-b;u[k]=u[k]+b;u[l]=u[l]+b;
   }
   if(z.l<Q/8)return false;
   I f=2*at2(v,z)/v,h=inv(D+sq(z));
   G=G+w*f;
   H=H+w*(z*h-part(f,2))/D;
   for(int j=0;j<6;j++)g[j]=g[j]-2*w*h*u[j];
  }
  d=G;
  for(int j=0;j<6;j++){
   Vec a=s;a[j]=a[j]+1;
   g[j]=g[j]+H*(volume2(a)-D+part(s[j^1],4));
   d=d-g[j]*s[j];
  }
  return true;
 }
};

bool test(const Box&b,const Plane&p,const Rates&r,Z G,Z low,Z high) {
    ++attempts;
    FlatRate a[6]={r.side[0],r.side[1],r.side[2],r.side[3],r.side[4],r.side[5]};
    const int gg[]={0,2,5};
    Z cost=gb.r;
    for(int i:gg){
        if(!a[i].init(b,i))return false;
        cost+=a[i].error;
    }
    PhiTangent hi,lo;
    bool ok1=hi.init(b,budget-mu);
    bool ok2=low<8*Q&&lo.init(b,budget);
    bool ok3=true;
    Lift L1,L2,L3;
    for(int k=0;k<64;k++){
        Z h=p.d,z=cost;
        for(int i:gg)z+=a[i].at(i,k);
        Z u=(ok1?hi.d.l+fm(mu.l,high)-z:0),w=(ok2?lo.d.l-cm(mu.r,low)-z:0);
        for(int i=0;i<6;i++){
            Z x=(k>>i&1)?b.r[i]:b.l[i];
            h+=fm(p.w[i],x);
            if(ok1)u+=fm(hi.g[i].l,x);
            if(ok2)w+=fm(lo.g[i].l,x);
        }
        ok1=ok1&&L1.add(u,h);
        ok2=ok2&&L2.add(w,h);
        ok3=ok3&&L3.add(G-z,h);
        if(!ok1&&!ok2&&!ok3)return false;
    }
    ++pass;
    return true;
}
} // FlatX38
