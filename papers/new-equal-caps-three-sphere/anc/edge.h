void edges(const Model &m){
 uint64_t n0=calls;
 auto test=[&](I x,bool last){
   Corr c(x);
   I y=c.k*b, g=m.t*y/(2*(1-m.t*y));
   V e=m.pre(root(b)*x,0,false),d=m.pre(root(b)*x,1,false);
   I M=hull(Pre(m,x,e+d*(-.600)).hp,Pre(m,x,e+d*(-.65)).hp);
   auto f=[&](auto&&self,I z,int n)->bool{
      ++calls;
      // z=sqrt(s/y), scale x^3
      I r=root(b)*x*z;
      I U=c.K+(1-sq(z))*(c.dK-g*c.K)+mu0*(r+2)*z/(2*root(b)*sq(1+r));
      // use the nonpositive term when helpful
      if(z.l>0) U=U-mu0*(r+2)*(1-sq(z))*g/(2*root(b)*sq(1+r)*z);
      if((M-U).pos())return true;
      if(n>35||z.width()<x.width()){if(last)cerr<<"edge "<<x<<" "<<z<<" "<<M<<" "<<U<<"\n";return false;}
      return self(self,{z.l,z.mid()},n+1)&&self(self,{z.mid(),z.h},n+1);
   };
   return (x.l>.94282||M.pos())&&f(f,{0,1},0);
 };
 if(m.cross)split(I(0,1),test);
 split(I(0,1.125),[](I s,bool pr){
    if(s.h<.79)return true;
    if(s.l<.7)return false;
    I t=3-3.75*s+s*nuMin(s,nz(b-a*s))/2;
    if(pr)cerr<<"Z "<<s<<" "<<t<<"\n";
    return t.pos();
 });
 cout<<"edge "<<calls-n0<<endl;
}
