// A joint restriction on short arcs of an edge link at separation sqrt(2).
// A nonconsecutive distance is used on each two-step subpath.
#include "../saturated/poly.h"
using Cell=array<I,6>; // r, |z| for each vertex
Z u=rt(pt(K/2)).h;
Z threshold,goal;
long long nodes;
int maxdepth;
struct Spoke{
    I r,z;
    Z lowcos;
    bool ok;
    Spoke(I r,I z):r(r),z(z),ok(false){
        I h=pt(r.l)*pt(r.l)+pt(z.l)*pt(z.l)-pt(K);
        assert(h.l>=0);
        // min of (rho+h/rho)/(2*r) on (0,u]
        if(h.l>=K/2)lowcos=divpos(pt(K/2)+h,pt(2*r.l)*rt(pt(K/2))).l;
        else lowcos=divpos(rt(h),pt(r.l)).l;
        assert(lowcos>=0);
        ok=lowcos<=K;
    }
};
Z bestcos(const Spoke& a,const Spoke& b,bool opposite){
    Z h=opposite?(a.z.h+b.z.h):(a.z-b.z).norm();
    I c=pt(h)*pt(h)-pt(2*K);
    Z top=-K;
    for(auto x:{a.r.l,a.r.h})for(auto y:{b.r.l,b.r.h}){
        top=max(top,divpos(pt(x)*pt(x)+pt(y)*pt(y)+c,pt(2*x)*pt(y)).h);
    }
    return min(K,top);
}
Z sine(Z c){
    assert(0<=c&&c<=K);
    return rt(pt(K)-pt(c)*pt(c)).h;
}
bool enough(const Spoke& a,const Spoke& b,Z x){
    if(x<threshold)return true;
    Z f=a.lowcos,g=b.lowcos;
    I c=pt(f)*pt(g)-pt(sine(f))*pt(sine(g));
    return x<c.l;
}
Z angle(Z x){
    if(x>=K)return 0;
    Z y=rt(pt(K)-pt(x)*pt(x)).l;
    return y>0?anglePt(x,y).l:0;
}
bool prove(int n,Cell c,int depth=0){
    nodes++;maxdepth=max(maxdepth,depth);
    Z rho=0;
    for(int i=0;i<min(3,n);i++){
        Z z=c[2*i+1].l;
        rho=max({rho,z,c[2*i].l-rt(pt(K)-pt(z)*pt(z)).h});
    }
    if(rho>u)return true;
    Z axis=rt(pt(K)-pt(rho)*pt(rho)).h;
    for(int i=0;i<min(3,n);i++){
        Z d=axis-c[2*i+1].l;
        if(d<0||c[2*i].h<rt(pt(2*K)-pt(d)*pt(d)).l)return true;
    }
    Spoke a(c[0],c[1]),b(c[2],c[3]);
    if(!a.ok||!b.ok)return true;
    Z x=bestcos(a,b,n==3);
    if(enough(a,b,x))return true;
    if(n>=3){
        Spoke d(c[4],c[5]);
        if(!d.ok||bestcos(a,d,n==4)<threshold)return true;
        Z y=bestcos(b,d,true);
        if(enough(b,d,y))return true;
        if(angle(x)+angle(y)>goal)return true;
    }
    if(depth>=96){
        printf("open");
        for(int i=0;i<2*min(3,n);i++)printf(" [%.9f %.9f]",c[i].l/double(K),c[i].h/double(K));
        puts("");
        return false;
    }
    int j=0;
    for(int i=1;i<2*min(3,n);i++)if(c[i].h-c[i].l>c[j].h-c[j].l)j=i;
    Z m=(c[j].l+c[j].h)/2;
    assert(c[j].l<m&&m<c[j].h);
    Cell d=c;c[j].h=m;d[j].l=m;
    return prove(n,c,depth+1)&&prove(n,d,depth+1);
}
int main(){
    setupAngles();
    assert(rat(883,1000)+6*rat(950,1000)>2*(PI+1));
    I r(K,K+u),z(0,u);
    for(int n:{2,3,4}){
        goal=rup(n==2?883:950,1000);
        threshold=sincosPt(goal).second.l;
        nodes=0;maxdepth=0;
        bool ok=prove(n,{r,z,r,z,r,z});
        printf("%s case %d nodes %lld depth %d sec %.2f\n",ok?"PASS":"INCOMPLETE",n,nodes,maxdepth,clock()/double(CLOCKS_PER_SEC));
        fflush(stdout);
        if(!ok)return 1;
    }
}
