void middle(const Model &m){
 auto before=calls;
 for(int i=0;i<2;i++){
   I rr=i?I(1.325):I(1.318);I al=i?I(.90):minAlpha;
   auto test=[&](I x,bool pr){
     I r=x*root(b),y=sq(r);
     if(y.h>=a.l&&y.l<=rr.h)return false;
     I j=y.l>rr.h?I(1):imin(1,root((a-rr)/(a-y)));
     V e=m.pre(r,0,false),d=m.pre(r,1,false);
     I bp=(e.db-d.db*I(dn(.642),up(.65)))*(1-al);
     I lower=bp+2*r*a*cb(j)*(inv(3)-sq(j)/5)*leftCurv;
     if(pr)cerr<<"mid "<<r<<" "<<lower<<" "<<bp<<" "<<j<<"\n";
     return lower.pos();
   };
   split({0,.94282},test);
 }
 cout<<"middle "<<calls-before<<endl;
}
