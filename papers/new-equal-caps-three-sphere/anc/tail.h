bool econt(const Model&m,I V,I g,I K,I M,I f,I x,bool pr){
 // divide q(y) times the continuation R1 by p times q_b^2 c^1.5
 I s=sq(x),w=1-s/b,H=1-g*w,r=s-1;
 I L=1-V*r+K*sq(r)+M*(r/2-1);
 I D= -V+2*K*r+M/2;
 I z=L*H-w*s*D;
 I zq=-L*m.t*b/(2*sq(m.qb))*w;
 if(M.h>0){
    // M/x term in L
    I d=H+w/2;
    if(x.l>0){z=z+M*d/x;zq=zq-M/x*m.t*b*w/(2*sq(m.qb));}
    else if(d.h>0)return false;
 }
 if(pr)cerr<<"econt "<<V<<" g "<<g<<" K "<<K<<" M "<<M<<" z "<<z<<" zq "<<zq<<" f "<<f<<"\n";
 return (f-nz(z)-nz(zq)).pos();
}
void eplain(const Model&m){
 auto f=[&](auto p,bool pr){
    if(econt(m,p[0],11.5-p[0],0,0,4.85,p[1],pr))return -1;
    return p[0].width()>4*p[1].width()?0:1;
 };
 divide<2>({I(dn(1.65),up(7.6)),I(0,root(b).h)},f);
}
void tc(const Model&m,Group p,int j){
 if(p.first)return;
 bool c=m.cross;
 I U=p.u,V=p.v,g=p.g,K=p.K,M=c?mu0:I(0),f=p.f;
 auto edgecheck=[&](I x,bool pr){
   return econt(m,V/U,g,K/U,M/U,f/imax(p.L,.0001),x,pr);
 };
 split({0,root(b).h},edgecheck);
 I bp=37.5*U-3*V,J=6*U+1.5*V;
 assert(K.l>=0&&g.l>2.5&&bp.l>0);
 auto step=[&](auto ar,bool print){
    I z=ar[0],t=ar[1],S=1.125*sq(z),T=b*(t+(1-t)*sq(z)),E=b*nz(1-sq(z))*t;
    Tri v(1,S,E,T);I s=S,w=2*(1-T/b),F,H;
    I D=-7.18*(1-w*(g+2)),G=3.58*(1-w*(g+3)),l=l0*(1-w*(g-1));
    I centre=2*bp*(s-1)*(T-a)+E*J;
    I hc=J+2*bp*(s-1);
    I zc=3-3.75*s+s*v.vmin/2;
    if(!c){
       I Z=sq(s-1)+E*nz(zc);
       if(hc.pos()||(centre+K*Z).pos())return -1;
    }else{
       I v2=K/2+D/12+G*(9*s-2*T)/31;
       I F0=K+D+(s+2)*G;
       I H0=K*(3-3.75*s)+3*G*sq(s)/31;
       I h=root(S),rt=root(T/3);
       I om=nz(rt*(M-2*l0*rt)+(l0*T/b-l));
       I r0=centre+sq(s-1)*F0+E*(H0+v.nu()*s*v2)+M*((s-3)/2-.75*E)+l*(2-s);
       if((h*r0+M/3).pos())return -1;
       if(h.l>0){
         if((r0+M/(3*h)+om/s).pos())return -1;
         F=F0+M*(h+2)/(2*h*sq(1+h))-l/s;
         H=H0+M*(1/(root(3)*s*(root(T)+root(a*s)))-.75)+v.nu()*(s*v2+om/(3*sq(s)));
         if(((F+2*a*bp).pos()&&(H+hc).pos())||(centre+sq(s-1)*F+E*H).pos())return -1;
         if(print)cerr<<"FT "<<F<<" "<<H<<" n "<<v.nu()<<" R "<<(centre+sq(s-1)*F+E*H)<<"\n";
       }
    }
    if(print)cerr<<"tc "<<j<<" g "<<g<<" K "<<K<<" u "<<U<<" V "<<V<<" bp "<<bp<<" s "<<s<<" T "<<T<<"\n";
    return z.width()>.3*t.width()?0:1;
 };
 divide<2>({I(0,1),I(0,1)},step);
}
void tail(const Model&m,Batch&H){
 eplain(m);
 uint64_t n=calls;
 for(int i=1;i<=5;i++)if((i!=4)==m.cross){
   for(Group &g:H.tail[i])tc(m,g,i);
   cout<<"tail "<<i<<" "<<calls-n<<endl;
 }
}
