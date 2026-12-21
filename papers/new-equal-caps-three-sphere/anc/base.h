void basecheck(const Model&m){
 auto before=calls;
 bool flag=m.cross;
 auto f=[&](I x,bool pr){
    I y=b*sq(x),r=root(b)*x;
    Corr c(x);
    V E=m.pre(r,0),D=m.pre(r,1);
    bool ok=true;
    for(I h:{flag?I(.600):I(.75),flag?I(.65):I(.793)}){
       V v=E+D*(-h);
       I B=v.b0,A=v.a0;
       I reg=A+(c.k-1)*B;
       Pre t(m,x,v);
       if(flag){
         ok&=(v.da-b*v.w).pos();
         // small-y bound and pre part on a..b
         if(y.l<a.h){
           I G=reg-(1-c.k)*capTop;
           I G1=G*c.x3+sq(1-c.k)*(l0-c.D-(2+c.k)*c.G);
           ok &= G.pos()&&G1.pos()&&(-B-(reserveB+capTop)).pos();
           if(pr)cerr<<"small "<<G<<" "<<G1<<" "<<B<<"\n";
         }
         if(y.h>=a.l){
           if(x.l<=0)return false;
           I A2=(r*v.dda-v.da)/(4*cb(r)),Bp=v.db/(2*r);
           I DC=l0-c.D-(2+c.k)*c.G;
           ok&= (A2+aLoss).pos()&&(Bp+bLoss).pos()&&(-Bp).pos()&&(-B-3).pos()&&(-v.da).pos();
           ok&= (DC+cLoss*c.x3).pos()&&(D.db/(2*r)).pos()&&(dbLimit-D.db/(2*r)).pos();
           if(pr)cerr<<"big "<<A2<<" "<<Bp<<" "<<B<<" "<<v.da<<" Dc "<<DC/c.x3<<" Db "<<D.db/(2*r)<<"\n";
         }
       }else{
         ok&=t.hp.pos()&&v.db.pos()&&(-B).pos();
         ok&=(y*t.J-2*(y-a)*t.bp).pos()||((v.da-b*v.w).pos()&&y.h<a.l);
         if(y.l<a.h)ok&=reg.pos();
         if(y.h>=a.l)ok&=(r*v.dda-v.da).pos();
         if(pr)cerr<<"600 "<<t.hp<<" "<<t.bp<<" "<<B<<" J "<<t.J<<" "<<y*t.J-2*(y-a)*t.bp<<" "<<reg<<" "<<r*v.dda-v.da<<"\n";
       }
    }
    return ok;
 };
 split(I(0,1),f);
 cout<<"base "<<flag<<" "<<calls-before<<endl;
}
