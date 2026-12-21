Params psolve(const Model&m,I v){
   I r=root(b);V basis[4]={m.eB,m.dB,m.lowextras(r,1,0),m.lowextras(r,0,1)};
   I M[4][5];
   for(int j=0;j<4;j++){
     V z=basis[j];
     M[0][j]=z.u/r;M[1][j]=z.w/r;M[2][j]=z.a0;M[3][j]=z.b0;
   }
   M[0][4]=1;M[1][4]=-v;M[2][4]=0;M[3][4]=-4.5;
   for(int j=0;j<4;j++){
     int i=j;for(int k=j+1;k<4;k++)if(absI(M[k][j]).l>absI(M[i][j]).l)i=k;
     swap(M[i],M[j]);
     for(int l=j+1;l<5;l++)M[j][l]=M[j][l]/M[j][j];
     for(int k=0;k<4;k++)if(k!=j)for(int l=j+1;l<5;l++)M[k][l]=M[k][l]-M[k][j]*M[j][l];
   }
   Params p{};p.beta=M[0][4];p.alpha=M[1][4];p.gam=M[2][4];p.gap=M[3][4];
   return p;
}
void lowpost(const Model&m){
 uint64_t n=calls;bool t=m.cross;
 I vmin=t?I(3.11):I(1.65),vmax=7.6;
 Params p1=psolve(m,vmin),p2=psolve(m,vmax);
 assert((p1.gam/(-p1.gap)-p2.gam/(-p2.gap)).pos());
 assert(p1.gap.h<0&&p2.gap.h<0);
 for(int i=0;i<2;i++){
    auto f=[&](I y,bool pr){
       I r=root(y);
       V v=m.post(r,i?p2:p1);
       Pre h(m,r/root(b),v);
       I N=y*(v.da-b*v.w)-(y-a)*v.db;
       I D=v.a0+(y/b-1)*v.b0;
       I dda=(r*v.dda-v.da)/(4*y*r);
       if(pr)cerr<<h.hp<<" B "<<v.b0<<" N "<<N<<" D "<<D<<" A'' "<<dda<<" B' "<<v.db/(2*r)<<"\n";
       return h.hp.pos()&&(-v.b0).pos()&&N.pos()&&(v.db-10*r).pos()&&(D.pos()||((dda+5).pos()&&y.l>=1.38))&&(y.h<=1.3799||(dda+5).pos());
    };
    split({i?(t?1.20999:1.05999):(t?1.302999:1.3333333),1.5},f);
 }
 cout<<"lowpost "<<t<<" "<<calls-n<<endl;
}
void lowpre(const Model &m){
 uint64_t n=calls;bool c=m.cross;
 I hmax=c?I(.755):I(.928);
 auto f=[&](I x,bool pr){
    I r=x*root(b);
    V e=m.pre(r,0),d=m.pre(r,1);
    for(I h:{c?I(.648):I(.792),hmax}){
       V v=e+d*(-h);Pre p(m,x,v);
       if(pr)cerr<<h<<" hp "<<p.hp<<" J "<<p.J<<" Ap "<<v.da<<" Bp "<<v.db<<" A2 "<<(r*v.dda-v.da)<<"\n";
       if(!(p.hp.pos()&&(v.da-b*v.w).pos()&&(-v.da).pos()))return false;
       if(!c&&!(v.db.pos()&&(r*v.dda-v.da).pos()))return false;
    }
    return true;
 };
 split({0,c?.933:.94281},f);
 cout<<"lowpre "<<c<<" "<<calls-n<<endl;
}
struct Tail{I r0,r1,H,B0,A0;};
Tail bins[]={{1.21,1.25,.69,4,5.9},{1.25,1.28,.67,5,7.2},{1.28,1.294,.658,6.15,9.0},{1.294,1.300,.653,7,10.25},{1.300,1.303,.65,7.43,10.95}};
void lowknot(const Model&m,int index){
 uint64_t n=calls;bool c=m.cross;
 Tail j=c?bins[index]:Tail{1.06,a,.928,0,0};
 if(c){
   auto vert=[&](I x,bool pr){
      I r=x*root(b),y=sq(r);if(y.l>j.r1.h)return true;
      if(y.h>=a.l)return false;
      I w=imin(1,root((a-j.r1)/(a-y)));
      V e=m.pre(r,0,false),d=m.pre(r,1,false);
      I low=e.db-d.db*I(dn(.648),j.H.h)+2*r*cb(w)*(j.B0+(1-sq(w))*j.A0);
      if(pr)cerr<<"vert "<<y<<" "<<w<<" "<<low<<"\n";
      return low.pos();
   };
   split({0,.933},vert);
 }
 auto f=[&](I t,bool pr){
    if(t.width()>.002)return false;
    I r=1+t/3,x=root(r);
    Params p=m.parameters(t,false);
    V v=m.post(x,p),u=m.pre(x,0)+m.pre(x,1)*(-p.h);
    I Ap=(v.da-u.da)/(2*x),Bp=(v.db-u.db)/(2*x),D=v.a0+(r/b-1)*v.b0;
    if(pr)cerr<<"p "<<p.h<<" W/p "<<p.v/p.p<<" B "<<v.b0<<" D "<<D<<" Ap "<<Ap<<" Bp "<<Bp<<" A' "<<v.da<<"\n";
    return (j.H-p.h).pos()&&(p.h-(c?.648:.792)).pos()&&(-v.b0).pos()&&D.pos()&&
      (Bp-j.B0).pos()&&(!c||(2*Ap-j.A0*(a-r)).pos())&&
      (c?(-v.b0/b-Ap).pos():(-v.da).pos())&&(p.v-(c?3.11:1.65)*p.p).pos();
 };
 split({(3*(j.r0-1)).l,min(1.,(3*(j.r1-1)).h)},f);
 cout<<"lowknot "<<c<<" "<<index<<" "<<calls-n<<endl;
}
