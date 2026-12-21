// Functions of x=sqrt(k), k=y/b, at pre-cutoff.
struct Pre {
    I J,bp,hp; // k^1.5 J, k^1.5 B', k^1.5 H'/q
    Pre(const Model&m,I x,V v){
       I r=root(b)*x,y=sq(r);
       J=x*x/root(b)*(v.da-b*v.w);
       bp=sq(x)*v.db/(2*root(b));
       hp=(r*v.dw-v.w-y*m.t*v.w/(1-y*m.t))/(2*b*root(b));
    }
};
I nuMin(I S,I E){
 I p=3*S+4.5*E;
 return 13.5*S/(p+root(27*E*S+20.25*sq(E)));
}
struct Tri {
   I k,S,E,T,s,Y,e,vmin,vmax;
   // S=s/k, E=e/k, T=Y/k; Hessian coordinate v=sum(x_j-s)^2=e*s*nu
   Tri(I k,I S,I E,I T):k(k),S(S),E(E),T(T),s(k*S),Y(k*T),e(k*E){
      vmin=0;vmax=9;
      if(S.l>0||E.l>0){
         vmin=imax(0,nuMin(S,E));
         if(S.l>0)vmax=imin(9,4.5+6.75*E/S+root(27*E*S+20.25*sq(E))*1.5/S);
         if(E.l>0)vmax=imin(vmax,b*S/E);
      }
   }
   I nu()const{return {vmin.l,vmax.h};}
   I Z(I n)const{return sq(s-1)+e*(3-3.75*s+s*n/2);}
};
I nz(I x){return imax(x,0);}
bool tritest(const Corr &c,const Pre&p,I z,I t,int mode,bool print){
 // z=sqrt(s/(1.125k)), T=aS+(b-aS)t. mode=0 pre. mode=1 cap. mode=2 cap600.
 I S=1.125*sq(z), T=b*(t+(1-t)*sq(z)),E=b*nz(1-sq(z))*t;
 if(mode){S=sq(z)/c.k;T=(a+nz(b*c.k-a)*t)/c.k;E=(a*nz(1-sq(z))+nz(b*c.k-a)*t)/c.k;}
 Tri v(c.k,S,E,T);
 I s=v.s,k=c.k,e=v.e,Y=v.Y,y=b*k,d2=sq(s-1);
 I pen,wcap;
 if(mode){
   s=sq(z);
   I w=nz(y-a);
   I wc=mode==2?imin(w120,slope120*w+intercept120):imin(w8,slope8*w+intercept8);
   I theta=t;
   wcap=wc;pen=wc*nz(imax(3*(1-s)-.25,1.5*(1-s))*theta-edgeShare*v.Z(v.vmin)/y)*c.x3;
 }
 I bp=2*p.bp; bp=mode?high(bp):low(bp);
 I pe=0; if(mode && s.l>=.84){ pe=wcap*nz(1.5*t/a-edgeShare*(3-3.75*s+s*v.vmin/2)/y)*c.x3;pen=imin(pen,e*pe);}
 // use coefficient a(s-1)^2+e(s-1)=(s-1)(Y-a)
 if(mode==2){
   I u=e*p.J+bp*(s-1)*nz(Y-a)-pen;
   if(print)cerr<<"600 "<<u<<" pen "<<pen<<"\n";
   return u.pos()||(s.l>=.84&&(p.J-pe-bp*nz(1-s)).pos());
 }
 I D=c.D+2*(1-T/b)*c.dD,G=c.G+2*(1-T/b)*c.dG;
 I h=root(S),r=c.x*h;
 I mu=mu0,lam=l0;
 I coeff=sq(s-1);
 I em=k*(p.J+bp*(s-1)+c.K*(3-3.75*s)+G*3*sq(s)/31);
 I m=k*s*(c.K/2+D/12+G*(9*s-2*Y)/31);
 I rt=root(T/3);
 I om=nz(rt*(mu-2*lam*rt)); // mu sqrt(T/3)-lambda T/b
 I f0=a*bp+c.K+D+(s+2)*G;
 if(S.h<.18||S.l<=0){
    I v0=mu/3;
    I r0=h*(coeff*f0+E*(em-.75*mu*c.x3+v.nu()*m)+
       mu*c.x*(s-3)/2+lam*T/b*k*(2-s)-pen)+v0;
    if(r0.pos()||S.h==0)return r0.pos();
    if(S.l<=0)return false;
    if((r0+om/h).pos())return true;
 }
 I F=f0+mu*(r+2)/(2*h*sq(1+r))-lam*a/b;
 I L=em-.75*mu*c.x3+(mu/(root(3)*(root(T)+root(a*S)))-lam*d2/b)/S;
 I M=m+om/(3*sq(S));
 I H=L+v.nu()*M;
 I r1=F*d2+E*H-pen;
 if(mode){
   I loss=wcap*c.x3*imax(3*(1-s)-.25,1.5*(1-s))*t, credit=wcap*c.x*edgeShare/b;
   I alt=F*d2+E*H;
   I spent=(F+credit)*d2+E*(L+credit*k*(3-3.75*s)+v.nu()*(M+credit*k*s/2))-loss;
   r1=imax(r1,imin(alt,spent));
 }
 if(!mode&&!r1.pos()&&! (F.pos()&&H.pos())&&S.l>0){
   bool ok=true; I n=v.nu();
   for(int i=0;i<12;i++){
      I sub=meet(n,low(n)+(high(n)-low(n))*I(i,i+1)/12);
      I den=root(imax(.0001,1-2*sub*E/(3*S)));
      I h1=L+sub*(m+2*om/(3*sq(S)*den*(1+den)));
      if(!((F*d2+E*h1).pos()||(F.pos()&&h1.pos()))){ok=false;break;}
   }
   if(ok)return true;
 }
 if(print)cerr<<"T "<<T<<" s "<<s<<" E "<<E<<" nu "<<v.nu()<<" F "<<F<<" H "<<H<<" r "<<r1<<" pen "<<pen<<" J "<<p.J<<" bp "<<bp<<"\n";
 return r1.pos()||((!mode||s.l>=.84)&&F.pos()&&(H-k*pe).pos());
}
void shapes(const Model&m,int mode){
 uint64_t before=calls;
 // pre variables in dyadic slices, recursive verification of z,t
 auto verify=[&](I x,bool last){
    Corr c(x);I k=c.k;I r=root(b)*x;
    V e=m.pre(r,0,false),d=m.pre(r,1,false);
    I h1=mode==2?I(.75):I(.600);
    I h2=mode==2?I(.793):I(.65);
    Pre l(m,x,e+d*(-h1)),h(m,x,e+d*(-h2));
    Pre p=l;
    p.J=hull(l.J,h.J);
    if(mode==0){
       I hm=(b*k).l<=a.h?h2:imin(h2,trimH+hSlope*b*(1-k));
       p.bp=hull(l.bp,Pre(m,x,e+d*(-hm)).bp);
    } else p.bp=hull(l.bp,h.bp);
    auto step=[&](auto&&self,I z,I t,int depth)->bool{
       ++calls;
       if(tritest(c,p,z,t,mode,false))return true;
       if(depth>30&&x.width()<1e-6){tritest(c,p,z,t,mode,true);cerr<<"x "<<x<<" z "<<z<<" t "<<t<<"\n";exit(2);}
       double dz=z.width(),dt=t.width();
       if(!last&&max(dz,.35*dt)<x.width()*(mode?3:2))return false;
       if(dz>.35*dt)return self(self,{z.l,z.mid()},t,depth+1)&&self(self,{z.mid(),z.h},t,depth+1);
       return self(self,z,{t.l,t.mid()},depth+1)&&self(self,z,{t.mid(),t.h},depth+1);
    };
    return step(step,I(0,1),I(0,1),0);
 };
 split(I(mode?.9428:0,1),verify);
 cout<<"tri "<<mode<<" "<<calls-before<<endl;
}
