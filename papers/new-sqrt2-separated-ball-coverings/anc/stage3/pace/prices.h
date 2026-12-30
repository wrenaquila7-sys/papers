#pragma once
#include "../../stage2/cut/poly.h"
#include "../../stage1/prices.h"
namespace mix {
constexpr Z unit=K/(1<<21);
constexpr int blocked=1000000000;
constexpr int goal=0;
using Costs=array<int,cornerCount>;
using Matrix=array<Costs,17>;
using Values=array<Z,cornerCount>;
const I db=frac(5,24)*rt(pt(5*K))*ipi;
const I mu=db*(frac(5,12)+divpos(pt(25*K),pt(4*K)*ipi)*(pt(K)-divpos(pt(2*K),rt(pt(3*K)))));
const I om=divpos(rt(pt(27*K)),pt(4*K)*mu);
constexpr int type[4][4]={{0,1,1,2},{1,3,4,5},{1,4,3,5},{2,5,5,6}};
constexpr int adj[6][4]={{2,5,4,3},{2,4,5,3},{0,5,4,1},{0,4,5,1},{0,3,2,1},{0,2,3,1}};
constexpr int scale=100000000;
struct Mark{
    int link,n;
    int row[6],contrast[6][3];
    void make(int mask){
        auto f=[&](int i){return mask>>i&1;};
        link=4*(f(2)+2*f(5))+f(4)+2*f(3);
        n=popcount(unsigned(mask));
        if(!mask)link=16;
        for(int i=0;i<6;i++){
            auto [a,b,c,d]=adj[i];
            int A=f(a),B=f(b),C=f(c),D0=f(d);
            row[i]=2*type[3-A-2*B][3-C-2*D0]+f(i^1);
            contrast[i][0]=A-B+C-D0;
            contrast[i][1]=A+B-C-D0;
            contrast[i][2]=A-B-C+D0;
        }
    }
} marks[64];
Z coef[3][14][15];
I knots[6][31]; // w4, 7/6 w3, w0, w1, w2, w3
Z knot(int i){return flo(W(30+i)*K,40);}
void startup(){
    setupAngles();
    for(auto&a:coef)for(auto&b:a)for(auto&c:b){
        long long z;assert(scanf("%lld",&z)==1&&abs(z)<=1200000000);c=z;
    }
    for(int i=0;i<64;i++)marks[i].make(i);
    for(int j=0;j<=30;j++){
        knots[0][j]=frac(data4[4][j],1000000);
        I w=frac(data4[3][j],1000000);
        if(j>=5&&j<=7)w=rt(frac(3,4))*frac(304853,1000000)+frac(48,25)*rt(pt(2*K))*rt(frac(9,10))*frac(15,100)+frac((j-6)*228049,1000000);
        knots[1][j]=frac(7,6)*w;
        for(int k=0;k<3;k++)knots[k+2][j]=frac(data4[k][j],1000000);
        knots[5][j]=w;
    }
    #include "../r4/curvature.inc"
}
I tab(int j,Z x){
    // x is an exact fixed point. Truncating 40*x selects the true interval.
    assert(x>=3*K/4&&x<=3*K/2);
    Z l=40*x-30*K;
    int i=min(29,int(l/K));
    return knots[j][i]+pt(l-i*K)*(knots[j][i+1]-knots[j][i]);
}
I ramp(Z x){return imin(frac(83,100),pt(7*(x-3*K/4)));}
I weight(int j,Z x){return j==1?imax(tab(1,x),ramp(x)):tab(j,x);}
// Piecewise linear weight with a bounded residual from one chosen slope.
// Only the feasible part of X is used.
J charge(int j,const J& X,const J& t){
    I s=X.span();
    Z a=max(s.l,3*K/4),b=min(s.h,3*K/2);assert(a<=b);
    I w=weight(j,a),v=weight(j,b);
    Z m=(a==b)?0:clamp(rat(v.l-w.l,b-a),-16*K,16*K);
    Z center=X.v();
    auto diff=[&](Z x){return pt(m)*pt(x-center);};
    I l=tab(j,a)-diff(a),r=ramp(a)-diff(a);
    I d=w-diff(a);
    auto take=[&](Z y){
        I h=tab(j,y)-diff(y);
        if(j==1){
            I u=ramp(y)-diff(y);
            d=hull(d,imax(hull(l,h),hull(r,u)));
            r=u;
        }else d=hull(d,h);
        l=h;
    };
    // Split at the floor of each knot. On the first unit after a split
    // the change of slope can cost < 100 units relative to interpolation.
    int j0=max(1,int(40*a/K)-29);
    int j1=min(29,int(40*b/K)-30);
    Z cap=3*K/4+rat(83,700);
    auto split=[&](Z y){if(a<y&&y<b)take(y);};
    for(int k=j0;k<=j1;k++){
        if(j==1&&k==5)split(cap);
        split(knot(k));
    }
    if(j==1&&(j0>5||j1<5))split(cap);
    take(b);
    d=d+pad(100);
    Z v0=d.l+(d.h-d.l)/2;
    J p=X;p.c[0]=0;
    J g=(J(v0)+pt(m)*p)*t;
    I extra=(d-pt(v0))*t.span();
    g.e+=extra.norm();
    return g;
}
// Supply an affine lower bound in the three angular variables.
// Retain all mixed terms involving a height.
Values linearize(const J& v){
    auto isAngle=[](int k){return k==0||k==1||k==3;};
    Z zero=v.v()-v.e;
    for(int i=0;i<D;i++){
        Z a=v.c[quad(i,i)];
        if(isAngle(i)){
            for(int j:{0,1,3})if(j!=i)a-=(abs(v.c[quad(max(i,j),min(i,j))])+1)/2;
        }
        zero+=min(Z(0),a);
    }
    Values w{};
    w[0]=zero;
    for(int i=0;i<D;i++){
        int z=1<<i;
        for(int j=0;j<z;j++){
            Z u=v.c[1+i];
            for(int k=0;k<i;k++)if(!isAngle(i)||!isAngle(k))
                u+=(j>>k&1)?v.c[quad(i,k)]:-v.c[quad(i,k)];
            w[j+z]=w[j]+u;w[j]-=u;
        }
    }
    return w;
}
struct Wedge{
    bool flat=false;
    J T[6],t[6],y;
    J ha,hb;
    J radiusGain() const{
        // On these inputs Y+sum g also pays for 6 times the radius defect.
        if(t[0].lo()<rup(65,100)||t[0].hi()>rat(12,10)||T[0].hi()>rat(89,100))return J();
        auto x=pt(t[0].lo()),y=pt(ha.hi()+hb.hi());
        if(y.l<x.l||y.h>2*K+K/10)return J();
        Z q=(ha-hb).span().norm();
        I L=x*x*(frac(1,2)-x*x*frac(1,24));
        if(L.l<=0)return J();
        I r=divpos(pt(K)-divpos(pt(q)*pt(q),pt(2*L.l)),pt(2*K)-L);
        if(r.l<=0)return J();
        auto sinlow=[](I t){return t*(pt(K)-t*t*frac(1,6));};
        I gain=pt(6*K)*(pt(K)-pt(T[0].hi())*frac(2,3))*r*imin(sinlow(x),sinlow(y));
        if(gain.l<=0)return J();
        return pt(gain.l)*(ha+hb-t[0]);
    }
    J X[6],U[6],x2[6],xy[3],h[6][3],h2[6][3];

    uint32_t allowed()const{
        // A claimed five-edge must pass ANGLE with its other four gaps.
        uint32_t bits=UINT32_MAX;
        for(int j=1;j<6;j++){
            Z y=T[j].lo();
            if(y<rat(95,100))continue;
            assert(y<=3*K/2);
            I a2=pt(y)*frac(2,3);a2.h=min(a2.h,K);
            I v=rt(pt(K/2))+rt(pt(K)-a2);
            I u=rt(pt(K)-divpos(pt(K/2),a2));
            Z g=2*anglePt(v.h,u.l).l;
            if(y>=(frac(3,2)*frac(970383,1000000)*frac(970383,1000000)).h||t[j].lo()+4*g>2*(PI+1)){
                static constexpr uint32_t keep[]={0,0x55555555u,0x33333333u,0x0f0f0f0fu,0x00ff00ffu,0x0000ffffu};
                bits&=keep[j];
            }
        }
        return bits;
    }
    void features(){
        for(int i=0;i<6;i++){
            X[i]=8*(T[i]-J(K));U[i]=5*t[i]-J(2*PI)-J(I(0,2));
            x2[i]=sq(X[i]);
        }
        for(int j=0;j<3;j++)xy[j]=X[2*j]*X[2*j+1];
        for(int i=0;i<6;i++){
            auto [aa,bb,cc,dd]=adj[i];
            const J &a=X[aa],&b=X[bb],&c=X[cc],&d=X[dd];
            h[i][0]=pt(K/2)*(a-b+c-d);
            h[i][1]=pt(K/2)*(a+b-c-d);
            h[i][2]=pt(K/2)*(a-b-c+d);
            for(int j=0;j<3;j++)h2[i][j]=sq(h[i][j]);
        }
    }
    J dot(int i,const Mark& M,int block)const{
        const Z *w=coef[block][M.row[i]];
        W v[L]={},e=0;
        v[0]=W(w[0])*K;
        auto add=[&](Z k,const J& t){
            if(!k)return;
            e+=W(abs(k))*t.e;
            for(int j=0;j<L;j++)v[j]+=W(k)*t.c[j];
        };
        add(w[1],X[i]);add(w[2],X[i^1]);add(w[3],U[i]);add(w[4],U[i^1]);
        add(3*w[5],y);add(w[9],x2[i]);add(w[10],x2[i^1]);add(w[11],xy[i/2]);
        for(int j=0;j<3;j++){
            add(w[6+j]*M.contrast[i][j],h[i][j]);add(w[12+j],h2[i][j]);
        }
        J r;
        for(int j=0;j<L;j++)r.c[j]=flo(v[j],scale);
        r.e=L+cei(e,scale);
        return r;
    }
    // Secant of a clipped angle, with an interval containing all residuals.
    static J clip(const J& q,I l,I h){
        I t=q.span();
        if(t.h<=l.l)return J(l);
        if(t.l>=h.h)return J(h);
        if(t.l>=l.h&&t.h<=h.l)return q;
        auto g=[&](I x){return imin(h,imax(l,x));};
        I a=pt(t.l),b=pt(t.h);
        Z slope=t.l==t.h?0:clamp(rat(g(b).l-g(a).l,t.h-t.l),Z(0),K);
        J d=q-J(q.v());
        auto diff=[&](I x){return g(x)-pt(slope)*(x-pt(q.v()));};
        I r=hull(diff(a),diff(b));
        for(auto k:{l,h})if(k.l<=t.h&&t.l<=k.h)r=hull(r,diff(k));
        Z c=r.l+(r.h-r.l)/2;
        J w=J(c)+pt(slope)*d;
        w.e+=r.h-c;
        return w;
    }
    array<J,4> choices(int i){
        auto& v=t[i];
        auto& x=T[i];
        J a=v-J(halfpi);
        J g4=charge(2,x,a);
        // w1, w2 vanish up to T=1.15. At 1.275 and above both vanish too.
        if(x.hi()>rat(115,100)&&x.lo()<rup(1275,1000)){
            g4=g4+charge(3,x,clip(a,frac(-36,1000),frac(12,1000)))
                 +charge(4,x,clip(a,frac(-135,1000),frac(45,1000)));
        }
        J g6=charge(5,x,v-J(fracpi(1,3)));
        J g7=charge(1,x,v-J(fracpi(2,7)));
        J g3=charge(0,x,J(fracpi(2,3))-v);
        return {g4,g6,g7,g3};
    }
    // Give an upper bound on the minimum at the axis by any eligible price.
    // Two separate lower supports use a0>=0 and full a0, respectively.
    // Choose one support uniformly on the whole box.
    void unmarked(Costs &dest){
        if(flat){
            J b=t[0]-J(fracpi(1,3));
            auto v=linearize(frac(4,5)*b-charge(5,T[0],b)+frac(45,400)*t[0]);
            for(int a=0;a<cornerCount;a++)dest[a]=int(flo(v[a],unit));
            return;
        }
        Values tail{};
        for(int j=1;j<6;j++){
            auto h=choices(j);
            int start=(t[j].hi()<=fracpi(1,3).l&&T[j].hi()<=rat(115,100))?1:0;
            Values low=linearize(h[start]);
            Z x=T[j].lo(),z=T[j].v(),v=T[j].hi();
            auto take=[&](Values& u,const Values& p){
                for(int i=0;i<cornerCount;i++)u[i]=min(u[i],p[i]);
            };
            auto line=[&](int w,int i){
                return J(knots[w][i])+(knots[w][i+1]-knots[w][i])*(40*T[j]-J((30+i)*K));
            };
            auto seg=[&](int k,int p){
                return clamp(int(40*z/K)-30,k,p);
            };
            if(t[j].lo()>=halfpi.h+rup(45,1000) && x>=rup(1175,1000)){
                J D=t[j]-J(halfpi);
                auto piece=[&](int i){
                    return linearize(line(2,i)*D+frac(12,1000)*line(3,i)+frac(45,1000)*line(4,i));
                };
                Values v4;v4.fill(100*K);
                if(x<=knot(18)+1)take(v4,piece(17));
                // The knot at 1.225 is concave for .045 <= D < .0793, so segments 18 and 19 are supports only on
                // their own subintervals [1.2,1.225] and [1.225,1.25]; take both where the cell meets both
                if(x<=knot(19)+1&&v>=knot(18))take(v4,piece(18));
                if(x<=knot(20)+1&&v>=knot(19))take(v4,piece(19));
                if(v>=knot(20))take(v4,piece(seg(20,22)));
                low=v4;
            }
            if(start==1&&v<=rup(1025,1000)-1){
                J D=t[j]-J(fracpi(1,3));
                auto six=[&](int i){return linearize(line(5,i)*D);};
                Values v6;v6.fill(100*K);
                if(x<=knot(2)+1)take(v6,six(seg(0,1)));
                for(int i=2;i<7;i++)if(x<=knot(i+1)+1&&v>=knot(i))take(v6,six(i));
                if(v>=knot(7))take(v6,six(seg(7,10)));
                low=v6;
                if(t[j].lo()<fracpi(2,7).h){
                    J ramp=z<rat(75,100)+rat(83,700)?7*(T[j]-J(3*K/4)):J(frac(83,100));
                    take(low,linearize(ramp*(t[j]-J(fracpi(2,7)))));
                }
                start=2;
            }
            for(int m=start+1;m<4;m++){
                
                if(m==2 && t[j].lo()>=fracpi(2,7).h)continue;
                if(m==3){
                    Z u=min(T[j].hi(),3*K/2);
                    Z rho=isqrt(W(K-cei(2*u,3))*K);
                    if(rho&&t[j].hi()<4*anglePt(K,rho).l)continue;
                }
                Values z=linearize(h[m]);
                for(int a=0;a<cornerCount;a++)low[a]=min(low[a],z[a]);
            }
            for(int a=0;a<cornerCount;a++)tail[a]+=low[a];
        }
        J L6=frac(4,5)*(t[0]-J(fracpi(1,3)));
        int n=6;
        for(int j=1;j<6;j++)if((T[j].lo()>=rup(135375,100000)&&t[j].lo()>=halfpi.h)
                    || (T[j].lo()>=rup(1275126,1000000)&&t[j].lo()>=rup(17,10)))n--;
        // A lower bound on Y+sum g valid throughout this cell.
        if(t[0].hi()<=rat(19,100))n=min(n,4);
        Z bonus=0;
        auto add=[&](int Tlo,int Thi,int tlo,int thi,int v){
            if((Tlo==750 || T[0].lo()>=rup(Tlo,1000))&&T[0].hi()<=rat(Thi,1000)
                  &&t[0].lo()>=rup(tlo,1000)&&t[0].hi()<=rat(thi,1000))
                bonus=max(bonus,rat(v,1000));
        };
        #include "../reserve/targets.inc"
        if(t[0].lo()>=rup(7,10)&&t[0].hi()<=rat(102,100)){
            Z run=rat(102,100)-t[0].hi();
            if(T[0].lo()>=rup(79,100)&&T[0].hi()<=rat(86,100))
                bonus=max(bonus,min(rat(92,1000),run)/5);
            if(T[0].lo()>=rup(81,100)&&T[0].hi()<=rat(85,100))
                bonus=max(bonus,3*min(rat(115,1000),run)/10);
        }
        auto prices=choices(0);
        bool shortAngle=t[0].hi()<=rat(3,10)&&T[0].hi()<=rat(89,100);
        auto extra=linearize(shortAngle?frac(45,100)*t[0]:radiusGain());
        W best=-W(K)*100000;
        int ref=0;
        for(int i:{1,2})if(prices[i].v()<prices[ref].v())ref=i;
        Values base=linearize(n*(L6-prices[ref]));
        // In a nearly saturated cell rank by gains near the tangent face.
        auto slack=linearize(ha+hb-t[0]);
        bool near=*min_element(slack.begin(),slack.end())<1024;
        for(int m=0;m<4;m++){
            if(m==3){
                Z l=max(T[0].lo(),3*K/4);
                Z rho=isqrt(W(K-flo(2*l,3))*K)+1;
                if(t[0].lo()<4*anglePt(K,rho).h)continue;
            }
            const J& g=prices[m];
            for(int use=0;use<2;use++){
                Values v=linearize(use?n*L6+y-(n-1)*g:n*(L6-g));
                for(int a=0;a<cornerCount;a++)v[a]+=use?tail[a]:bonus+extra[a];
                Z least=INT64_MAX;
                W q=0;
                int count=0;
                for(int a=0;a<cornerCount;a++)if(!near||abs(slack[a])<1024){
                    least=min(least,v[a]-base[a]);q+=v[a]-base[a];count++;
                }
                if(!count){least=0;q=accumulate(v.begin(),v.end(),W(0));}
                else q+=W(least)*count;
                if(q<=best)continue;
                best=q;
                for(int a=0;a<cornerCount;a++){
                    Z val=flo(v[a],n*unit);
                    assert(abs(val)<100*(K/unit));
                    dest[a]=int(val);
                }
            }
        }
    }
    #include "improve.inc"
    void lower(uint32_t flags,Matrix &out){
        for(auto&v:out)v.fill(blocked);
        if(flags&1)unmarked(out[16]);
        if(!(flags>>1))return;
        features();
        // A marked member can pay the five-test minimum at a six-edge.
        J l6=frac(4,5)*(t[0]-J(fracpi(1,3)));
        J l4=frac(43,100)*(J(halfpi)-t[0]);
        Values alt=linearize(l6-charge(1,T[0],t[0]-J(fracpi(2,7))));
        auto avg=[](const Values &v){return accumulate(v.begin(),v.end(),W(0));};
        W altSum=avg(alt);
        for(uint32_t f=flags&~1u;f;f&=f-1){
            int m=2*countr_zero(f);
            const Mark& M=marks[m];
            auto a=linearize(-dot(0,M,1));
            if(altSum>avg(a))a=alt;
            if(t[0].hi()>rat(11,10)){
                auto b=linearize(l6-l4-dot(0,M,2));
                if(avg(b)>avg(a))a=b;
            }
            auto &r=out[M.link];
            for(int i=0;i<cornerCount;i++){
                Z val=flo(a[i]-rup(1,50000),unit);
                assert(abs(val)<100*(K/unit));
                r[i]=min(r[i],int(val));
            }
        }
    }
};
}
