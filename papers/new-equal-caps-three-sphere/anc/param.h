I alpha(int j){return j==0?I(0):j==1?minAlpha:j==2?I(.9):I(1);}
struct Group{
 bool first=true;
 I u,v,g,K,f,al,eta,L;
 void add(I p,I w,I a,I k,I ph,I h,I mu,I ell){
   auto save=[&](I&z,I x){z=first?x:hull(z,x);};
   save(u,p);save(v,w);save(g,a);save(K,k);save(f,ph);save(al,h);save(eta,mu);save(L,ell);first=false;
 }
};
const int NB=40;
struct Batch{
 Group tail[6][NB];
 int npar=0;
 void params(const Model&m,int j,bool hi,I X);
};
void Batch::params(const Model&m,int j,bool hi,I X){
 uint64_t before=calls;
 bool c=m.cross;I al=alpha(j);
 auto test=[&](I x,bool pr){
    ++npar;
    if(x.width()>(hi?.025:.01))return false;
    Params p=m.parameters(x,hi);
    I y=p.r,v=p.v,h=p.h,w=p.Wc,L=p.L,U=p.p;
    if(!U.pos())return false;
    I g=11.5-v/U-2*(I(3)*3.58-7.18-l0)*al/(4.5*U);
    I K=-.455*al+((hi||j)?edgeShare*w/b:I(0));
    bool ok=L.pos()&&h.pos()&&v.pos()&&(g-2.5).pos()&&(L-h*sq(p.dc)).pos();
    if(j){
       ok&=(h-.600).pos()&&(.65-h).pos()&&(U*4.5-reserveB*al).pos()&&(w8*al-w).pos();
       if(!hi){
         ok&=(h-.642).pos()||(j==3);
         ok&=(L-midL).pos();
         I d=nz(a-y);
         CapCheck r(m,y,a,16);
         I B=L*d*(r.W*d+2*a*r.Up/3);
         ok&=(capTop-B).pos();
         ok&=(4.35*al-L).pos();
         if(pr)cerr<<"Bcap "<<B<<" L "<<L<<"\n";
       }else{
         // A_c(b)/(b-r)
         
         I AC=p.capA; // scale by 1-z using the integral below
         ok&=(hIntercept+hSlope*p.dc-h).pos()&&(L-highL).pos();
         ok&=(lowerA-p.ratio).pos();
         if(pr)cerr<<"A "<<AC<<" delta "<<p.dc<<"\n";
       }
    }
    if(!c&&hi)ok&=(h-.75).pos()&&(.793-h).pos()&&(w120-w).pos();
    if(!hi&&!j)ok&=(v/U-1.65).pos()&&(7.6-v/U).pos()&&(p.f-4.85*U).pos();
    if(pr)cerr<<"p="<<U<<" h="<<h<<" v="<<v/U<<" f="<<p.f/U<<" W="<<w<<" g="<<g<<" K="<<K<<" L="<<L<<"\n";
    if(!ok)return false;
    if(!hi&&!j)return true;
    I u=j?U/al:U,vv=j?v/al:v,kk=j?K/al:K;
    if(g.width()>.10||u.width()>.009||vv.width()>.015||kk.width()>.018)return false;
    if(!hi&&j&&x.width()>.003)return false;
    int idx=min(NB-1,max(0,int((x.mid()-X.l)/(X.h-X.l)*NB)));
    tail[c?(hi?5:j):4][idx].add(u,vv,g,kk,p.f/U,al,w/U,p.dc);
    return true;
 };
 split(X,test);
 cout<<"par "<<c<<" "<<j<<" "<<hi<<" "<<calls-before<<endl;
}
void params(const Model&m,Batch&H){
 auto x=[](I y){return (y-1)*3;};
 H.params(m,0,false,m.cross?I(dn(.63),x(r8).h):I(dn(.18),1));
 if(m.cross){
   H.params(m,1,false,{x(r8).l,x(1.318).h});
   H.params(m,2,false,{x(1.318).l,x(1.325).h});
   H.params(m,3,false,{x(1.325).l,1});
 }
 H.params(m,m.cross?3:0,true,{0,1});
}
