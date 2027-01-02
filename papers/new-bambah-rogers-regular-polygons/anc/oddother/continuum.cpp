// Scaled check using explicit ridge and contact, series in the
// half-angle tangent for chord shifts, pairing primitive terms at each vertex.
#include "jet.h"
#include <fstream>
#include <string>
#include <vector>
#include <ctime>
using std::string;
using std::vector;
struct Row {char type;int j,k; vector<B> coeff;};
vector<Row> rows;
void readTable(){
    std::ifstream in("data/family.coef");
    char c,slash;int j,k,d,p,a;
    while(in>>c>>j>>k>>d){
        Row r{c,j,k,{}};
        for(int i=0;i<=d;i++){CHECK(in>>p>>slash>>a);CHECK(slash=='/'&&a==1000000);r.coeff.push_back(B(p)/a);}
        rows.push_back(r);
    }
    CHECK(in.eof()&&rows.size()==9&&rows[7].coeff.empty()&&rows[8].coeff.empty());
}
template<class T> T coefficient(const Row& r,T q){
    if(r.coeff.empty())return T(ball(0.00001));
    T a=r.coeff.back();
    for(int i=int(r.coeff.size())-2;i>=0;i--)a=q*a+r.coeff[i];
    return a;
}
template<class T> T loss(T q,T z){return .5*sq(z*sc(.5*q*z));}
template<class T> T height(T q,array<T,3> t,int s){
    T w=-2*cosj(2*(PI-q)/3);
    T x=loss(q,t[0]-s),y=loss(q,t[1]-1),z=loss(q,t[2]-1);
    T d=(x+(s==1?w*y+z:y+w*z))/(2+w);
    return (d-loss(q,T(.5)))/(1-sq(q)*d);
}
template<class T> T ridge(T q,T y,T z){
    T e=(loss(q,z-1)-loss(q,y-1))/(2*sinj((PI-q)/3));
    return q*e*ar(sq(q)*e);
}
template<class T> T contact(T q){
    T w=(PI-q)/3,s=2*sinj(w);
    T v= -loss(q,T(.5))/(s+rt(sq(s)+sq(sinj(q*.5))));
    return 2*q*v*ac(sq(q)*v);
}
template<class T> T area(T q,array<T,3> t,T h){
    T q2=sq(q); T product=1,deficit=0;
    for(int i=0;i<3;i++){
        T x=(t[(i+1)%3]-t[i]+(i==2?B(4)/3:B(-2)/3))*.5;
        T y=x*sc(q*x);
        deficit=deficit+sq(y);
        product=product*y;
    }
    T z=2*h+q2*sq(h);
    return 1.5*z+(1+q2*z)*(q*product/b-deficit);
}
template<class T> T target(T q){
    T x=contact(q);array<T,3> t{x,.5,1-x};
    return area(q,t,height(q,t,1));
}
template<class T> struct Obj{T val,col0,col1;};
template<class T> bool objective(T q,array<T,3> t,T h,Obj<T>& o,bool piv=false){
    array<T,3> E,U,V;
    T R=1+sq(q)*h;
    for(int i=0;i<3;i++){
        T end=t[(i+1)%3]+(i==2?2:0),g=PI/3+.5*q*(end-t[i]-B(2)/3);
        T s=sinj(g),a=1-sq(R*s);
        if(a.f.l<=0)return false;
        T den=cosj(g)+rt(a);
        if(den.f.l<=0)return false;
        T y=h*s/den;
        if((sq(q)*y).f.norm()>.5)return false;
        E[i]=2*y*ac(sq(q)*y);
        U[i]=t[i]-q*E[i];V[i]=end+q*E[i];
    }
    o.val=area(q,t,h);o.col0=0;o.col1=0;
    for(int l=0;l<9;l++){
        auto& z=rows[l];T c=coefficient(z,q),s=0;
        for(int i=0;i<3;i++){
            if(z.type=='L'){
                T mid=t[i]+q*(E[(i+2)%3]-E[i])*.5;
                T len=E[(i+2)%3]+E[i];
                s=s+len*cosj((PI*z.j)*mid)*sc((PI*(.5*z.j))*q*len)/(4*b);
            }else{
                T x=(PI*z.j)*U[i]+(PI*z.k)*V[i],y=(PI*z.k)*U[i]+(PI*z.j)*V[i];
                s=s+(z.type=='s'?sinj(x)-sinj(y):cosj(x)+cosj(y));
            }
        }
        if(piv&&l>=7){if(l==7)o.col0=s;else o.col1=s;}
        else o.val=o.val+c*s;
    }
    return true;
}
B Qall(-.285601,.241701);
B section(B range,int k,int n){
    return {k? range.l+(range.r-range.l)*k/n:range.l,k+1<n?range.l+(range.r-range.l)*(k+1)/n:range.r};
}
long tries=0;
B xs(0),hs(.09),ms(.2),del0(0),del1(0);
double detmin=100;
template<int N> J<N> surface(J<N> q,J<N> y,J<N> z,Obj<J<N>>& obj,bool piv){
    J<N> x=ridge(q,y,z);
    array<J<N>,3> t{x,y,z};
    CHECK(objective(q,t,height(q,t,1),obj,piv));
    return x;
}
long proved=0;
void contactVerify(B range,int dep=0){
    using T=J<2>;
    tries++;T q(range),x=contact(q);
    array<T,3> t{x,.5,1-x};
    B h=height(q,t,1).f,mu=area(q,t,T(h)).f;
    B rc=(.375*sc(q*.75)*sc(q*.25)/cosj(q)).f;
    B translate=B(range.norm())*(rc-h).norm()+(1+square(range)*h)*x.f.norm();
    CHECK((translate+(1+square(range)*h)*.5).r<.68);
    CHECK((cosj(q*.5)*sc(q)/cosj(q)).f.l>.98);
    Obj<T> obj;
    T tau=surface(q,T::var(.5,0),T::var(1-x.f,1),obj,true);
    CHECK(tau.f.l<=x.f.r&&x.f.l<=tau.f.r);
    auto g=obj.val.g,a=obj.col0.g,c=obj.col1.g;
    B det=a[0]*c[1]-a[1]*c[0];
    if(det.l>0||det.r<0){
        B u=(c[0]*g[1]-c[1]*g[0])/det,v=(a[1]*g[0]-a[0]*g[1])/det;
        if(max(u.norm(),v.norm())<0.0000099){
            detmin=min(detmin,max(det.l,-det.r));
            del0=unite(del0,u);del1=unite(del1,v);
            xs=unite(xs,x.f);hs=unite(hs,h);ms=unite(ms,mu);proved++;
            return;
        }
    }
    CHECK(dep<30);
    for(int i=0;i<2;i++)contactVerify(section(range,i,2),dep+1);
}
void contactCheck(){
    for(int i=0;i<65536;i++)contactVerify(section(Qall,i,65536));
    printf("pivot intervals: %ld tried, %ld accepted, min abs det %.9g\n",tries,proved,detmin);
    show("x",xs);show("h (hull with .09)",hs);show("mu",ms);
    show("delta 1",del0);show("delta 2",del1);
    CHECK(xs.norm()<.0197&&ms.l>.157&&ms.r<.267);
}
void localCheck();
void searchCheck(int,int);
int main(int argc,char** argv){
    setvbuf(stdout,nullptr,_IOLBF,0);
    CHECK(argc>=2&&std::fegetround()==FE_TONEAREST&&inc(0)*2>0&&dec(0)*2<0);
    populate();readTable();string mode=argv[1];
    if(mode=="contact")contactCheck();
    else if(mode=="local")localCheck();
    else {CHECK(mode=="search"&&argc==4);searchCheck(atoi(argv[2]),atoi(argv[3]));}
    printf("PASS %s, %.2fs CPU\n",argv[1],clock()/double(CLOCKS_PER_SEC));
    return 0;
}
long visits[2]{},accepted[2]{};
double marginH=10,marginQ=10,marginK=10,marginY=10;
using LBox=array<B,4>; // q,x,t1,t2
bool slopes(LBox z,double& qmin,double& smin,double& hmin){
    using F=J<1>;
    F q=z[0],x=F::var(z[1],0),y=z[2],v=z[3],tau=ridge(q,y,v);
    array<F,3> t{x,y,v};
    F p=height(q,t,1),m=height(q,t,-1);
    qmin=-(p-m).g[0].r;
    if(qmin<=0)return false;
    Obj<F> o;smin=100;
    if(x.f.r>=tau.f.l){
        if(!objective(q,t,p,o))return false;
        smin=min(smin,-o.val.g[0].r);
    }
    if(x.f.l<=tau.f.r){
        if(!objective(q,t,m,o))return false;
        smin=min(smin,o.val.g[0].l);
    }
    if(smin<=0)return false;
    t[0]=F(z[1]);
    B cap{min(p.f.l,m.f.l),min(p.f.r,m.f.r)};
    if(!objective(q,t,F::var(cap-B(0,.050001),0),o))return false;
    hmin=o.val.g[0].l;
    return hmin>0;
}
void localCells(LBox z,int type,int depth){
    visits[type]++;
    if(type==0){
        using T=J<2>;Obj<T> out;
        T tau=surface(T(z[0]),T::var(z[2],0),T::var(z[3],1),out,false);
        auto h=out.val.h;
        B det=h[0]*h[2]-square(h[1]);
        if(tau.f.norm()<.059&&h[0].r<0&&det.l>0){
            marginK=min({marginK,-h[0].r,det.l});
            accepted[type]++;return;
        }
    }else{
        double qm,sm,hm;
        if(slopes(z,qm,sm,hm)){
            marginQ=min(marginQ,qm);marginY=min(marginY,sm);marginH=min(marginH,hm);
            accepted[type]++;return;
        }
    }
    CHECK(depth<36);
    int k=0;double width=0;
    for(int i=0;i<4;i++){
        if(type==0&&i==1)continue;
        double v=(i==0?.65:1)*(z[i].r-z[i].l);
        if(v>width){width=v;k=i;}
    }
    for(int a=0;a<2;a++){
        auto y=z;y[k]=section(z[k],a,2);localCells(y,type,depth+1);
    }
}
void localCheck(){
    for(int i=0;i<36;i++){
        LBox z{section(Qall,i,36),ball(.060001),B(.449999,.550001),B(.949999,1.050001)};
        for(int k=0;k<2;k++)localCells(z,k,0);
        if(i%6==5)printf("through band %d: Hessian %ld/%ld, signs %ld/%ld, CPU %.2fs\n",i,accepted[0],visits[0],accepted[1],visits[1],clock()/double(CLOCKS_PER_SEC));
    }
    printf("positive lower bounds: d_h %.9g, -d_x(fit difference) %.9g, signed slopes %.9g, min(-K11,det) %.9g\n",marginH,marginQ,marginY,marginK);
}

using Rng=array<B,5>; // q, h, t0,t1,t2
using AD=J<5>;using Val=J<0>;
struct Normals{array<int,3> j;};
template<class T> bool support(T q,array<T,3> t,T h,Normals ns,T& c){
    T sum=0,s=0;
    for(int i=0;i<3;++i){
        int a=(i+1)%3,d=(i+2)%3;
        T gap=2*PI/3+q*(B(ns.j[d]-ns.j[a]+(d==0?2:0))-B(2)/3);
        if(gap.f.l<=0||gap.f.r>=PI.l)return false;
        T w=sinj(gap);
        sum=sum+w; s=s+w*loss(q,t[i]-ns.j[i]);
    }
    // Any positive scaling is allowed. Use average weights to cancel q changes.
    if(sum.f.l<=0)return false;
    c=h+loss(q,T(.5))-(1+sq(q)*h)*(s/sum);
    return true;
}
B arc(double w){
    if(w<=0)return 0;
    if(w>=1)return PI*.5;
    B x=w,z=root(1-square(x));
    B y=w<.79?x/(1+z):z/(1+x);
    B a=2*y*special<0>(y,ATANC).f;
    return w<.79?a:PI*.5-a;
}
B clipped(const Rng& box,B area){
    B q=box[0],R=1+square(q)*box[1],val=area;
    for(int i=0;i<3;i++){
        B u=box[i+2],v=box[(i+1)%3+2]+(i==2?2:0),g=PI/3+q*(v-u-B(2)/3)*.5;
        B l=R*cs(g).y;
        B d(arc(l.l).l,arc(l.r).r);
        B shift=(d-g)/q;
        u=u-shift; v=v+shift;
        for(auto& f:rows){
            B a=coefficient(f,q);
            V c=cs(PI*(f.j*u+f.k*v)),d=cs(PI*(f.j*v+f.k*u));
            if(f.type=='L')val=val+a*(d.y-c.y)/(4*b*q*PI*f.j);
            else val=val+a*(f.type=='c'?c.x+d.x:c.y-d.y);
        }
    }
    return val;
}
long count[10]{},nodes=0;
int maxdepth=0;
double worst=-1;
bool closed(B x,int i){
    if(x.r>=0)return false;
    worst=max(worst,x.r);count[i]++;return true;
}
void globalCell(Rng z,int level){
    maxdepth=max(maxdepth,level);nodes++;
    if(nodes%500000==0)printf("%ld nodes, depth %d %.1fs\n",nodes,maxdepth,clock()/double(CLOCKS_PER_SEC));
    // sum t in [1,2], equivalently -1/3 <= s <= 0.
    for(int i=0;i<3;i++){
        B u=B(1,2)-z[(i+1)%3+2]-z[(i+2)%3+2],v=z[2+i];
        if(u.r<v.l||u.l>v.r){count[0]++;return;}
        z[2+i]=v.clip(u);
    }
    B q=z[0];
    double qmin=max(q.l,-q.r);
    for(int i=0;i<3;i++){
        B d=z[(i+1)%3+2]-z[2+i]+(i==2?B(4)/3:-B(2)/3),a=d*q;
        if(d.l>6||d.r< -6||a.r<(-2*PI/3).l||a.l>(PI/3).r){count[0]++;return;}
    }
    array<Val,3> t{z[2],z[3],z[4]};
    B ap=area(Val(q),t,Val(z[1])).f;
    if(ap.r< -4.2){count[1]++;return;}
    if(qmin>.05&&closed(ap+B(3)*.449/(4*b*qmin)+B(3)*.222-.157,2))return;
    // Choose up to eight valid normal triples near box centre.
    Normals nearest{};
    for(int i=0;i<3;i++)nearest.j[i]=2*int(std::floor(z[i+2].mid()/2))+1;
    Normals which[8];int nc=0;
    for(int mask=0;mask<8;mask++){
        Normals trial=nearest;
        for(int i=0;i<3;i++)if(mask&(1<<i))trial.j[i]+=(z[i+2].mid()>nearest.j[i]?2:-2);
        Val v;
        if(!support(Val(q),t,Val(z[1]),trial,v))continue;
        if(v.f.l>0){count[3]++;return;}
        if(v.f.r>-.5)which[nc++]=trial;
    }
    if(z[2].norm()<=.06&&(z[3]-.5).norm()<=.05&&(z[4]-1).norm()<=.05){
        B a=height(Val(q),t,1).f,d=height(Val(q),t,-1).f;
        if(z[1].l>=(B(min(a.r,d.r))-.05).r){count[4]++;return;}
    }
    Rng shift;
    double lengths[5],score[5];AD y[5];Val m[5];
    for(int i=0;i<5;i++){
        y[i]=AD::var(z[i],i);m[i]=Val(z[i].mid());shift[i]=z[i]-m[i].f;
        lengths[i]=shift[i].norm();
        score[i]=lengths[i]*(i==0?3:1);
    }
    // Coarse boxes first, until variables are small enough for slopes to help.
    if(max({score[1],score[2],score[3],score[4]})<.5){
        array<AD,3> T{y[2],y[3],y[4]};Obj<AD> o;
        if(objective(y[0],T,y[1],o)){
            AD f=o.val-target(y[0]);
            if(closed(f.f,5))return;
            array<Val,3> tc{m[2],m[3],m[4]}; Obj<Val> center;
            CHECK(objective(m[0],tc,m[1],center));
            B value=center.val.f-target(m[0]).f;
            AD G[8];Val C[8];int l=0;
            for(int i=0;i<nc;i++){
                if(support(y[0],T,y[1],which[i],G[l])&&support(m[0],tc,m[1],which[i],C[l]))l++;
            }
            double best=1e100;const int none=-1;
            auto use=[&](int a,double x,int h,double r){
                CHECK(x>=0&&r>=0&&std::isfinite(x)&&std::isfinite(r));
                B top=value;
                if(a>=0)top=top-x*C[a].f;
                if(h>=0)top=top-r*C[h].f;
                double split[5];
                for(int i=0;i<5;i++){
                    B slope=f.g[i];
                    if(a>=0)slope=slope-x*G[a].g[i];
                    if(h>=0)slope=slope-r*G[h].g[i];
                    B change=slope*shift[i];
                    split[i]=change.norm()+.015*lengths[i];
                    top=top+change;
                }
                if(top.r<best){
                    best=top.r;
                    if(max({lengths[1],lengths[2],lengths[3],lengths[4]})<.085)
                        for(int i=0;i<5;i++)score[i]=split[i];
                }
            };
            use(none,0,none,0);
            for(int i=0;i<l&&best>=0;i++){
                double a=G[i].g[1].mid(),t=f.g[1].mid();
                if(a>.1&&t>0)use(i,t/a,none,0);
                for(int j=0;j<i;j++)for(int k=2;k<5;k++){
                    double u=G[i].g[k].mid(),v=G[j].g[k].mid(),w=G[j].g[1].mid(),s=f.g[k].mid();
                    double det=a*v-w*u;
                    if(abs(det)<1e-7)continue;
                    double x=(t*v-s*w)/det,r=(s*a-t*u)/det;
                    if(x>0&&r>0)use(i,x,j,r);
                }
            }
            if(closed(B(best),6))return;
        }else if(qmin>.05&&closed(clipped(z,ap)-target(Val(q)).f,7))return;
    }
    int k=std::max_element(score,score+5)-score;
    if(level>105||z[k].mid()<=z[k].l||z[k].mid()>=z[k].r){
        for(int i=0;i<5;i++)show("stuck",z[i]);
        CHECK(false);
    }
    for(int i=0;i<2;i++){auto a=z;a[k]=section(z[k],i,2);globalCell(a,level+1);}
}
void searchCheck(int part,int total){
    CHECK(part>=0&&part<total&&total<=128);
    B q=section(Qall,part,total);
    show("q",q);
    globalCell({q,B(-1.25,.42),B(-4.34,4),B(-3.67,4.67),B(-3.01,5.34)},0);
    long s=0;
    printf("part %d/%d nodes %ld depth %d leaves",part,total,nodes,maxdepth);
    for(int i=0;i<8;i++){s+=count[i];printf(" %ld",count[i]);}
    printf(" worst %.10g\n",worst);CHECK(2*s==nodes+1);
}
