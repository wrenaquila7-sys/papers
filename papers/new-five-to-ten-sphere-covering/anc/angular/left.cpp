// Small-radius comparison. C++17, round to nearest, contraction off.
#include "calib/iv.h"
#include <initializer_list>
using std::min; using std::max;
I sq(I a){return a*a;}
double rootup(I a){
    assert(a.hi()>0);
    double v=std::sqrt(a.hi())*1.000000001;
    assert(sq(I(v)).lo()>a.hi());
    return v;
}
// Only nonnegative arguments are needed. Reduce to exp_tiny.
I exp1(I a){assert(a.mag()<12.7); return ipow(exp_tiny(a/256),256);}
I expU(I a){return exp1(a.hi());}
I expL(I a){return exp1(a.lo());}
// upper bound for (1+x*t)^(-(c/x)), x>=0, t>=0. Use log through fourth.
I neg(I t,I c,I x){
    I u=x*t;
    assert(u.mag()<.99);
    return expU(-c*t*(1-u*(I(1)/2-u*(I(1)/3-u/4))));
}
I log3(I t,I c,I x){
    I u=x*t;
    return expU(c*t*(1-u*(I(1)/2-u/3)));
}
struct Vol{
    I frac[2],arg[2],k;
    Vol(I x,I s,I l,I D){
        I e=(1+4*x)*(1+5*x), f=(1+6*x)*(1+7*x);
        for(int j:{0,1}){
            I p=j?1+x*(15-20*x):1+x*(10-x*(27-20*x));
            I q=j?1+x*(38+x*(475-x*(1378-840*x))):1+x*(29+x*(253-x*(1117-x*(1546-840*x))));
            frac[j]=(f*sq(p)/(q*e*(j?I(1):D))).lo();
            arg[j]=(q/(p*f)).lo();
            assert(frac[j].lo()>0 && arg[j].lo()>0);
        }
        k=(D/(4*sq(l)*(1+x)*(1+3*x))*log3(s/(l*(1+x)),.5,x)).hi();
    }
    I upper(I x,I S,I l,I D,double ylo) const {
        I ell1=l+D*x*ylo;
        double top=0;
        for(int j:{0,1}){
            I term=neg((S-x*ylo)*arg[j]/ell1,.5+2*x,x);
            top=max(top,(1-frac[j]*(1-term)).hi());
        }
        return (k*(1+2*top*neg(D*ylo/l,.5+2*x,x))/3).hi();
    }
};
struct Data {
    I x,s,D,l,S,C,L,w,g,cX,sk,theta;
    double ymax;
    Vol vol;
    Data(I X,I T):x(X),s(T),D(1-x),l(1-s),S(s/D),vol(x,s,l,D){
        C=ipow(D,3)/(2*s*l); L=(2*s-1)/D;
        I b0=S*(1+2*x), norm=1-S*x/l;
        I bh=S*((1+x/l)/(norm*D)-1);
        I bp=(S/norm+b0)/expL(1);
        I v=rootup(s*x)/l;
        auto quad=[&](I t,I c){return (sq(t+rootup(sq(t)+4*c))/(4*D)).hi();};
        ymax=max(quad(v*(b0+2*bp),b0+bh),quad(2*v*(b0+bp),bh));
        assert(ymax>0 && norm.lo()>0 && (S-x*ymax).lo()>0);
        I f=1+x*(5-12*x);
        I r=f/(l*(1+x)*(1+2*x));
        I w1=(((1-4*sq(x))*(1+x))/f).lo();
        w=1/(1+x*(1-2*x)/l);
        g=(1/((1-w1)*log3(r,(1+x)/2,x)+w1*(1+x*r))).lo();
        cX=x*(8*(1+4*x)/((1+x)*(1+2*x))+2/((1-2*x)*(1-3*x)));
        sk=2*sq(D)*x*(3/(1+x)-1/D)/((1-2*x)*(1-3*x));
        theta=l/(l+x);
    }
};
struct Stats {double gap=1000,F=1000; long count=0,parts=0;};
bool pass(const Data& b,double low,double high,Stats &p,bool control=false) {
    const auto [x,s,D,l,S,C,L,w,g,cX,sk,theta,ymax,vol]=b;
    p.count++;
    double lo=max(0.,low),hi=min(high,ymax);
    if(lo>hi)return true;
    I k=vol.upper(x,S,l,D,lo);
    if(control) k=8*k;
    I target=theta*(1-neg(D*hi/l,.5,x))/hi;
    I a=1-S, m=rootup(s*x*hi/D), u=m+x*hi;
    I r0=g, r1=(w-x).lo(), r2=(S+m)*sk;
    I r3=2*s*l*x/ipow(D,3), r4=x*D/(1-2*x);
    for(int t:{0,4,2,6,8,5}){
        I z=I(t)/8, amount=z*C*L;
        I gamlo=expL(-amount*hi), gamhi=expU(-amount*lo);
        I cost=lo>0?(1-expL(-amount*lo))/lo:amount;
        I base=target-cost-gamhi*(1-z)*C*L;
        if(base.lo()<.00001)continue;
        for(int j:{12,16,20,9,24,28,6,35,40,50,60,70,85,100,120,150,180,220,260,300,350,400,500,600,700,800,1000,1200,1500,1800,2200,2600,3000,4000,5000}){
            I h=I(j)/10,h2=sq(h);
            I ent;
            if((h*(2*s-S)).hi()<=2) ent=2+2*h*S/3;
            else {
                int i=1;while((ipow(I(27)/10,i)).lo()<(1+2*h*s).hi())i++;
                ent=2+2*i;
            }
            I c=1+4*h*a, c3=2*h+2*(a+x*hi)*h2;
            I cp=ent*h2*r3+max(0.,(h2*(1-z)*L-4*h).hi())*hi*x;
            I G=c*r0-c3*r2-cp-h2*cX/4;
            I F=gamlo*C*G-k;
            if(F.lo()<.00001)continue;
            I rr=c*r1-c3*u-(8*h+2*h2)*r4-cp;
            I J=3*c3*s;
            I loss=2*D*k-(rr.lo()>0?gamlo:gamhi)*C*rr+x*sq(gamhi*C*J)/(4*F.lo());
            I gap=base-S*max(0.,loss.hi());
            if(gap.lo()>.00001){
                p.gap=min(p.gap,gap.lo());p.F=min(p.F,F.lo());return true;
            }
        }
    }
    return false;
}
bool ys(const Data& b,double lo,double hi,int split,Stats& p){
    if(pass(b,lo,hi,p))return true;
    if(split<=0)return false;
    double a=(lo+hi)/2;
    // Start with larger y in harder boxes.
    return ys(b,a,hi,split-1,p)&&ys(b,lo,a,split-1,p);
}
bool solve(double a,double b,double l,double h,int depth,Stats& p){
    p.parts++;
    if(depth<8){
        if(depth%2==0)return solve(a,b,(l+h)/2,h,depth+1,p)&&solve(a,b,l,(l+h)/2,depth+1,p);
        return solve((a+b)/2,b,l,h,depth+1,p)&&solve(a,(a+b)/2,l,h,depth+1,p);
    }
    Data data(box(a,b),box(l,h));
    if(ys(data,0,data.ymax,4+depth/4,p))return true;
    if(depth>=23){
        printf("refused x=[%.10g,%.10g] s=[%.10g,%.10g] ymax %.6g\n",a,b,l,h,data.ymax);return false;
    }
    if(depth%2==0)return solve(a,b,(l+h)/2,h,depth+1,p)&&solve(a,b,l,(l+h)/2,depth+1,p);
    return solve((a+b)/2,b,l,h,depth+1,p)&&solve(a,(a+b)/2,l,h,depth+1,p);
}
bool test(int n,int s0,int s1){
    Stats p;
    bool ok=solve(0,(I(1)/n).hi(),(I(s0)/1000).lo(),(I(s1)/1000).hi(),0,p);
    printf("n >= %d   s [%d,%d]/1000  %s   %ld rectangles  %ld y tests  min F > %.6g   min gap > %.6g\n",
        n,s0,s1,ok?"PASS":"FAIL",p.parts,p.count,.999*p.F,.999*p.gap);
    fflush(stdout);return ok;
}
int main(int argc,char**argv){
    if(argc==4)return !test(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]));
    bool ok=true;
    for(auto a: std::vector<std::array<int,3>>{
      {34,520,600},{35,600,610},{40,610,620},{50,620,630},{60,630,640},
      {80,640,650},{100,650,660},{150,660,675},{200,675,690},{300,690,700},
      {500,700,720},{1000,720,740},{2000,740,755},{4000,755,770},
      {10000,770,785},{18600,785,800},{50000,800,815},{100000,815,820}
    })ok &= test(a[0],a[1],a[2]);
    Data b(I(1)/35,I(3)/5);Stats p;
    assert(pass(b,.08,.08001,p));
    assert(!pass(b,.08,.08001,p,true));
    puts("control refused eightfold volume cost");
    return !ok;
}
