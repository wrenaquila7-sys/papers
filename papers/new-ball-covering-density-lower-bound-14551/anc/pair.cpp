// Deterministic single-threaded verifier of the mixed tetrahedra.
// C++20 with __int128. Build with integer UB trapping as in verify.py.
// No data dependencies, no random seeds, no externally supplied leaves.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <utility>

using std::array;
using std::max;
using std::min;
using Z = std::int64_t;
using W = __int128;
#ifndef BITS
#define BITS 40
#endif
static_assert(BITS >= 39 && BITS <= 41);
constexpr Z O = Z(1)<<BITS;
constexpr Z two = 2*O;
[[noreturn]] void fail(int line) {
    std::fprintf(stderr, "certificate failed at source line %d\n",line);
    std::exit(1);
}
#define CHECK(e) do { if (!(e)) fail(__LINE__); } while (0)
Z small(W x) {
    CHECK(std::numeric_limits<Z>::min() <= x && x <= std::numeric_limits<Z>::max());
    return Z(x);
}
Z floor_div(W x,Z d) { CHECK(d>0); return small(x>=0 ? x/d : -1-((-1-x)/d)); }
Z ceil_div(W x,Z d) { return -floor_div(-x,d); }
// C++20 right shift is floor division for signed values.
Z md(Z a,Z b) { return small(W(a)*b >> BITS); }
Z mu(Z a,Z b) { return -small(-W(a)*b >> BITS); }
Z rd(Z a,Z b) { return floor_div(W(a)*O,b); }
Z ru(Z a,Z b) { return ceil_div(W(a)*O,b); }
Z rs(Z x) {
    CHECK(x>=0);
    const W n=W(x)*O;
    const double y=std::sqrt(double(n));
    CHECK(y>=0 && y<double(Z(1)<<55));
    Z u=Z(y);
    while (W(u)*u>n) --u;
    while (W(u+1)*(u+1)<=n) ++u;
    CHECK(W(u)*u<=n && W(u+1)*(u+1)>n);
    return u;
}
struct I {
    Z l,h;
    explicit I(Z a=0):l(a),h(a){}
    I(Z a,Z b):l(a),h(b){}
};
I frac(Z a,Z b) { return I(rd(a,b),ru(a,b)); }
I operator+(I a,I b) { return I(a.l+b.l,a.h+b.h); }
I operator-(I a,I b) { return I(a.l-b.h,a.h-b.l); }
I operator*(Z k,I a) { CHECK(k>=0); return I(k*a.l,k*a.h); }
I operator/(I a,Z k) { return I(floor_div(a.l,k),ceil_div(a.h,k)); }
I operator*(I a,I b) {
    if (a.l>=0 && b.l>=0) return I(md(a.l,b.l),mu(a.h,b.h));
    W p=W(a.l)*b.l,q=W(a.l)*b.h,r=W(a.h)*b.l,s=W(a.h)*b.h;
    return I(small(min({p,q,r,s})>>BITS),-small(-max({p,q,r,s})>>BITS));
}
I operator/(I a,I b) {
    CHECK(b.l>0);
    return I(rd(a.l,a.l<0 ? b.l : b.h),ru(a.h,a.h<0 ? b.h : b.l));
}
I sq(I a) {
    Z x=std::abs(a.l),y=std::abs(a.h);
    return I(a.l<=0 && a.h>=0 ? 0 : md(min(x,y),min(x,y)),mu(max(x,y),max(x,y)));
}
I root(I a) { CHECK(a.l>=0); return I(rs(a.l),rs(a.h)+1); }
I pos(I a) { return I(max(Z(0),a.l),max(Z(0),a.h)); }
Z magnitude(I a) { return max(-a.l,a.h); }
const I one(O);
const I gammaB=frac(660,10000), loss=frac(3300,10000), tau=frac(7360,10000);
const I rate2=frac(550,1000), rate1=frac(669,1000), pairRate=frac(677,1000);
// atan(x) in [S_30, S_31] for 0 <= x <= 1/2 (term counts).
I series(I x) {
    CHECK(x.l>=0 && x.h<=O/2);
    I y=sq(x),v=x,w=x;
    for (int k=1;k<30;++k) {
        w=w*y;
        if (k&1) v=v-w/(2*k+1);
        else v=v+w/(2*k+1);
    }
    return I(v.l,(v+w*y/61).h);
}
const I pi=16*series(frac(1,5))-4*series(frac(1,239));
constexpr int A=512;
array<I,A+1> arctan;
void init_atan() {
    for (int i=0;i<=A;++i)
        arctan[i]=i<=A/2 ? series(frac(i,A)) : pi/4-series(frac(A-i,A+i));
}
// 0 <= n <= d, both integers. The angle addition remainder is <1/A.
I ratio_atan(Z n,Z d) {
    CHECK(n>=0 && n<=d && d>0);
    int k=int(W(A)*n/d);
    W r=W(A)*n-W(k)*d, b=W(A)*d+W(k)*n;
    Z u=small((r*O)/b);
    CHECK(k>=0 && k<=A && u>=0 && u<=O/A);
    // atan(r/b) lies between u-u^3/3 and u+ulp in fixed-point units.
    I t=arctan[k];
    return I(t.l+u-(mu(mu(u,u),u)+2)/3,t.h+u+1);
}
I arg(Z y,Z x) {
    CHECK(y>0);
    if (x<0) return pi-arg(y,-x);
    if (x<y) return pi/2-ratio_atan(x,y);
    return ratio_atan(y,x);
}
I arg(I y,I x) {
    CHECK(y.l>0);
    return I(arg(x.h>=0 ? y.l : y.h,x.h).l,
             arg(x.l>=0 ? y.h : y.l,x.l).h);
}
I circle(I x) { return root(pos(one-sq(x))); }
I acos01(I x) {
    CHECK(x.l>=0 && x.h<=O);
    I y=circle(x);
    return I(y.l==0 ? 0 : arg(y.l,x.h).l,arg(y.h,x.l).h);
}
const I sqrt2=root(I(2*O)),sqrt3=root(I(3*O)),sqrt5=root(I(5*O));
const I gB=5*sqrt5*pi*root(frac(8,3))/18;
I regular;
I L(I z) { return loss*(sqrt2*z+one/sqrt3)/root(one+3*sq(z))-frac(1980,10000); }
I fee_at(Z s) {
    CHECK(0<s && s<=O/2);
    return pos(loss*(2*root(I(s))/3+root((one-2*I(s)/3)/3))-frac(1980,10000));
}

struct Count {
    Z nodes=0,leaves[4]={};
    int height=0;
    void enter(int h) {
        ++nodes;
        CHECK(h<=135 && nodes<=500000000);
        height=max(height,h);
    }
    void report(const char *label) const {
        Z m=0;
        for (Z n:leaves) m+=n;
        CHECK(nodes==2*m-1 && m>0);
        std::printf("%s %lld %d",label,(long long)nodes,height);
        for (Z n:leaves) std::printf(" %lld",(long long)n);
        std::puts("");
        std::fflush(stdout);
    }
};
void envelope(Count& c,bool diag,I z,I y,int depth) {
    c.enter(depth);
    if (diag) y=z;
    if (y.h<z.l) { ++c.leaves[0]; return; }
    z.h=min(z.h,y.h);
    y.l=max(y.l,z.l);
    const I u=circle(z), w=circle(y);
    const I P=z*(z*w+y*u);
    const I W0=y+root(3*sq(z)+sq(y))+z*(z*y-u*w);
    if (P.l>0 && W0.l>0) {
        I left=pos(L(I(z.h)))*(acos01(z)+acos01(y));
        I right=2*(diag?rate2:rate1)*arg(P.l,W0.h);
        if (left.h<right.l) { ++c.leaves[1]; return; }
    }
    if (diag || z.h-z.l>=y.h-y.l) {
        Z m=(z.h+z.l)/2; CHECK(z.l<m && m<z.h);
        envelope(c,diag,I(z.l,m),y,depth+1);
        envelope(c,diag,I(m,z.h),y,depth+1);
    } else {
        Z m=(y.h+y.l)/2; CHECK(y.l<m && m<y.h);
        envelope(c,diag,z,I(y.l,m),depth+1);
        envelope(c,diag,z,I(m,y.h),depth+1);
    }
}
void arrows() {
    CHECK(frac(314,100).h < pi.l && pi.h < frac(22,7).l);
    CHECK(gB.h<frac(16,5).l);
    CHECK(L(frac(1,50)).h<0 && fee_at(O/1024).h==0);
    const I l=fee_at(O/2), M=2*arg(sqrt3,I(5*O));
    CHECK(l.h<frac(1077,10000).l && M.l>(pi/5).h);
    CHECK((4*pi*l/(3*M)).h<pairRate.l && (rate2+8*l/5).h<pairRate.l);
    const I z(frac(1,50).l,frac(41,100).h);
    CHECK((6*sq(frac(41,100))).l>O);
    for (bool diag:{true,false}) {
        Count c;
        envelope(c,diag,z,I(z.l,O),0);
        c.report(diag?"diagonal":"single");
    }
}


// Squared edges in consecutive opposite pairs (01,23,02,13,03,12).
using Edges = array<I,6>;
constexpr int e[4][4]={{-1,0,2,4},{0,-1,5,3},{2,5,-1,1},{4,3,1,-1}};
constexpr int ends[6][2]={{0,1},{2,3},{0,2},{1,3},{0,3},{1,2}};
constexpr int star[4][3]={{0,2,4},{0,3,5},{1,2,5},{1,3,4}};
Z mid(I x) { return (x.l+x.h)/2; }
Edges center(const Edges &s) {
    Edges c;
    for (int i=0;i<6;++i) c[i]=I(mid(s[i]));
    return c;
}
I det(const Edges &s) {
    I a=s[0],b=s[2],c=s[4];
    I u=b+c-s[1], v=c+a-s[3], w=a+b-s[5];
    return a*b*c+(u*v*w-a*sq(u)-b*sq(v)-c*sq(w))/4;
}
I area16(I a,I b,I c) { return 4*a*b-sq(a+b-c); }
// Use eight endpoint triples (s,x,y). With these fixed the remaining
// three variables have independent affine terms. The concave quadratic
// in s may exceed linear interpolation by at most width(s)^2/8.
I normal(const Edges &d,int i) {
    auto [p,q]=ends[i];
    auto [a,b]=ends[i^1];
    I s=d[i],opp=d[i^1],x=d[e[p][a]],y=d[e[q][a]],z=d[e[p][b]],w=d[e[q][b]];
    W lo=W(100)*O*O,hi=-lo;
    for (Z S:{s.l,s.h}) for (Z X:{x.l,x.h}) for (Z Y:{y.l,y.h}) {
        Z u=S-X+Y,v=S+X-Y;
        W t=W(S)*(X+Y-S);
        lo=min(lo,t+W(u)*(u<0 ? z.h:z.l)+W(v)*(v<0 ? w.h:w.l)-2*W(S)*opp.h);
        hi=max(hi,t+W(u)*(u<0 ? z.l:z.h)+W(v)*(v<0 ? w.l:w.h)-2*W(S)*opp.l);
    }
    Z width=s.h-s.l;
    return I(floor_div(lo,two),ceil_div(4*hi+W(width)*width,8*O));
}
I zsolid(const Edges &s,const Edges &r,int j) {
    auto [a,b,c]=star[j];
    return r[a]*r[b]*r[c]+
        (r[a]*(s[b]+s[c]-s[a^1])+r[b]*(s[c]+s[a]-s[b^1])+r[c]*(s[a]+s[b]-s[c^1]))/2;
}

// P(s) = sum w_i w_j s_ij - (3/8)(sum w_i)^2 <= 0.
// Integer suggestions are proportional to a cofactor solve for
// circumcentre weights of the midpoint. No validity of that solve is used.
struct Plane {
    Z constant;
    array<Z,6> slope;
    explicit Plane(const Edges& s) {
        const Edges c=center(s);
        Z a[3],d[3],u[3];
        for (int i=0;i<3;++i) a[i]=c[2*i].l;
        for (int i=0;i<3;++i) {
            d[i]=2*a[i];
            u[i]=a[(i+1)%3]+a[(i+2)%3]-c[2*i+1].l;
        }
        Z w[4]={8*det(c).l};
        Z scale=1;
        for (int i=0;i<3;++i) {
            int j=(i+1)%3,k=(i+2)%3;
            w[i+1]=md(a[i],md(d[j],d[k])-md(u[i],u[i]))
                  +md(a[j],md(u[i],u[j])-md(d[k],u[k]))
                  +md(a[k],md(u[i],u[k])-md(d[j],u[j]));
            w[0]-=w[i+1];
        }
        for (Z x:w) scale=max(scale,std::abs(x));
        Z sum=0;
        constexpr int p=13;
        for (Z &x:w) { x=small(W(x)*(1<<p)/scale); sum+=x; }
        constexpr Z grid=O>>(2*p);
        constant=-3*sum*sum*(grid/8);
        for (int i=0;i<6;++i) slope[i]=w[ends[i][0]]*w[ends[i][1]]*grid;
    }
    Z minOn(const Edges& s) const {
        Z v=constant;
        for (int i=0;i<6;++i) v+=md(slope[i],slope[i]<0 ? s[i].h:s[i].l);
        return v;
    }
    bool contract(Edges& s) const {
        Z v=minOn(s);
        if (v>0) return false;
        for (int i=0;i<6;++i) {
            Z a=slope[i],width=s[i].h-s[i].l;
            if (md(std::abs(a),width)<=-v) continue;
            // The feasible coordinate is real. Round the retained width up.
            Z range=ru(-v,std::abs(a));
            if (a>0) s[i].h=s[i].l+range;
            else s[i].l=s[i].h-range;
        }
        return true;
    }
};
// The solid-angle tangent is evaluated as value + gradient.(s-x).
// Adding any nonnegative multiple of P preserves a lower bound.
Z tangent(const Edges& s,const Plane& p,bool weighted) {
    Edges x=center(s);
    I D=det(x);
    for (int k:{24,12,6,3,1}) {
        if (D.l>=O/1024 && area16(x[0],x[2],x[5]).l>0) break;
        for (int i=0;i<6;++i) x[i]=I(((k-1)*mid(s[i])+O)/k);
        D=det(x);
    }
    CHECK(D.l>=O/1024 && area16(x[0],x[2],x[5]).l>0);
    I v=root(D),value,cd;
    Edges len,grad;
    for (int i=0;i<6;++i) len[i]=root(x[i]);
    for (int j=0;j<4;++j) {
        I w=(weighted && j==3)?one+gammaB:one;
        I z=zsolid(x,len,j),g=2*arg(v,z)/v,f=w/(D+sq(z));
        value=value+w*g;
        cd=cd+(z*f-w*g/2)/D;
        for (int k=0;k<3;++k) {
            int i=star[j][k],m=star[j][(k+1)%3],n=star[j][(k+2)%3];
            I dz=(x[m]+x[n]-x[i^1]+2*len[m]*len[n])/(4*len[i])+(len[m]+len[n])/2;
            grad[i]=grad[i]-2*f*dz;
            grad[i^1]=grad[i^1]+f*len[i];
        }
    }
    Edges delta;
    for (int i=0;i<6;++i) {
        grad[i]=grad[i]+cd*normal(x,i^1)/2;
        delta[i]=s[i]-x[i];
    }
    const Z P=p.minOn(x);
    auto bound=[&](Z eta) {
        CHECK(0<=eta && eta<=512*O);
        Z v0=value.l+md(eta,P);
        for (int i=0;i<6;++i) v0+=((grad[i]+I(p.slope[i])*I(eta))*delta[i]).l;
        return v0;
    };
    Z best=bound(0);
    for (int i=0;i<6;++i) {
        Z a=p.slope[i],g=grad[i].l;
        if (W(a)*g<0 && W(std::abs(g))<=W(512)*std::abs(a))
            best=max(best,bound(rd(std::abs(g),std::abs(a))));
    }
    return best;
}
struct Geometry {
    Edges normalBox,len;
    I v;
    Z ell[4],sum,total;
    bool enclose(const Edges &s,bool needLower) {
        Edges c=center(s);
        I D=det(c);
        Z err=0,upperSum=0;
        for (int i=0;i<6;++i) {
            normalBox[i]=normal(s,i);
            err+=mu(magnitude(normalBox[i]),s[i^1].h-c[i^1].l);
            upperSum+=s[i].h;
        }
        err=(err+1)/2;
        D=D+I(-err,err);
        if (D.h<=0) return false;
        if (needLower && D.l<=0) {
            Z t=D.h;
            for (int k=0;k<64 && t>0;++k) {
                Edges corner;
                for (int i=0;i<6;++i) corner[i]=I(k>>i&1 ? s[i].h:s[i].l);
                t=min(t,det(corner).l);
            }
            D.l=max(Z(0),t);
        }
        v=root(pos(D));
        for (int i=0;i<6;++i) len[i]=root(s[i]);
        sum=0;
        for (int j=0;j<4;++j) {
            Z z=zsolid(s,len,j).h;
            Z angle=max(Z(0),arg(v.h,z).l);
            Z b=0,prod=O;
            for (int i:star[j]) {
                b+=4*s[i].h-s[i^1].l;
                prod=mu(prod,len[i].h);
            }
            if (b<=0) return false;
            Z q=max(O/128,(b+11)/12);
            Z g1=rd(O/2,mu(q,rs(q)+1)),g2=rd(O/2,prod);
            Z g3=small(min(W(100000)*O,2*W(angle)*O/v.h));
            ell[j]=max({g1,g2,g3});
            sum+=ell[j];
        }
        Z m=max(O/128,min(O,(upperSum+5)/6));
        total=max(sum,rd(regular.l,mu(m,rs(m)+1)));
        return true;
    }
};


constexpr Z large=10000*O;
Z capped(Z n,Z d) {
    CHECK(n>=0 && d>0);
    return W(n)*O>=W(large)*d ? large:ru(n,d);
}
// Conservative clipping in barycentric coordinates. A cut point is
// always the certified endpoint of the last bisection.
constexpr Z grid=3*(Z(1)<<14),den=grid*grid;
using Bary=array<Z,3>;
struct Clip {
    I out[3],opp[3];
    Z high=0,low=0,area=0;
    struct Pt { Bary t; Z lo,up; W norm; bool safe; };
    W cross(const Bary& t) const {
        return W(t[0])*t[1]*opp[2].l+W(t[1])*t[2]*opp[0].l+W(t[2])*t[0]*opp[1].l;
    }
    Pt point(Bary t) const {
        CHECK(t[0]+t[1]+t[2]==grid);
        Z a=0,b=0;
        for (int i=0;i<3;++i) {
            CHECK(t[i]>=0);
            a+=t[i]*out[i].l;
            b+=t[i]*out[i].h;
        }
        Z u=std::clamp(O*grid/2,a,b);
        W sub=cross(t);
        return {t,a/grid,b,W(b)*grid-sub,W(u)*(O*grid-u)<=W(O)*sub};
    }
    Pt cut(Pt y,Pt n,int steps) const {
        CHECK(y.safe && !n.safe);
        for (int step=0;step<steps;++step) {
            Bary t;
            for (int i=0;i<3;++i) t[i]=(y.t[i]+n.t[i])/2;
            Pt m=point(t);
            if (m.safe) y=m;
            else n=m;
        }
        return y;
    }
    Z dot(const Pt& a,const Pt& b) const {
        W x=W(a.lo+b.lo)*den;
        for (int i=0;i<3;++i)
            for (int j=0;j<3;++j)
                if (i!=j) x-=W(a.t[i])*b.t[j]*opp[3-i-j].h;
        return floor_div(x,2*den);
    }
    Z zlow(const Pt& a,const Pt& b,const Pt& c) const {
        auto norm=[&](const Pt& v) {
            return I(rs(max(Z(0),dot(v,v))),rs(max(Z(0),ceil_div(v.norm,den)))+1);
        };
        I A=norm(a),B=norm(b),C=norm(c);
        auto term=[](I k,Z d){ return md(d<0 ? k.h:k.l,d); };
        return md(A.l,md(B.l,C.l))+term(A,dot(b,c))+term(B,dot(c,a))+term(C,dot(a,b));
    }
    void tile(const Pt& a,const Pt& b,const Pt& c,bool safe) {
        Z d=std::abs((a.t[0]-c.t[0])*(b.t[1]-c.t[1])-(a.t[1]-c.t[1])*(b.t[0]-c.t[0]));
        if (!d) return;
        area+=d;
        if (safe) {
            CHECK(a.safe && b.safe && c.safe);
            Bary v;
            for (int i=0;i<3;++i) v[i]=a.t[i]+b.t[i]+c.t[i];
            W m=a.norm+b.norm+c.norm+W(3)*grid*(a.up+b.up+c.up)-cross(v);
            Z q=max(O/128,ceil_div(m,12*den));
            high+=rd(rd(d,2*den),mu(q,rs(q)+1));
        } else {
            Z p=md(a.lo,md(b.lo,c.lo));
            // All outgoing lengths squared are >= 1/1024.
            CHECK(p>0);
            Z t=capped(ru(d,2*den),p);
            if (out[0].l>=O/4 && out[1].l>=O/4 && out[2].l>=O/4) {
                Z z=zlow(a,b,c);
                if (z>4*p) t=min(t,capped(ru(2*d,den),z));
            }
            // Keep a finite certificate only while below a fixed ceiling.
            low=min(large,low+t);
        }
    }
    void triangle(Pt a,Pt b,Pt c,int steps) {
        if (a.safe==b.safe && b.safe==c.safe) {
            tile(a,b,c,a.safe);
            return;
        }
        // Relabel so that a is the only vertex with its status.
        if (a.safe==b.safe) std::swap(a,c);
        else if (a.safe==c.safe) std::swap(a,b);
        CHECK(a.safe!=b.safe && b.safe==c.safe);
        Pt u=a.safe ? cut(a,b,steps):cut(b,a,steps);
        Pt v=a.safe ? cut(a,c,steps):cut(c,a,steps);
        tile(a,u,v,a.safe);
        tile(b,c,u,b.safe);
        tile(u,c,v,b.safe);
    }
    Clip(const Edges& s,int j,int trial) {
        for (int i=0;i<3;++i) {
            int k=star[j][i];
            out[i]=s[k];
            opp[i]=s[k^1];
        }
        Pt vertices[3]={point({grid,0,0}),point({0,grid,0}),point({0,0,grid})};
        if (trial==0) triangle(vertices[0],vertices[1],vertices[2],9);
        else {
            Pt m=point({grid/3,grid/3,grid/3});
            for (int i=0;i<3;++i) {
                int k=(i+1)%3;
                Bary t{};
                t[i]=t[k]=grid/2;
                Pt edge=point(t);
                triangle(vertices[i],edge,m,trial==1 ? 7:13);
                triangle(edge,vertices[k],m,trial==1 ? 7:13);
            }
        }
        CHECK(area==den);
    }
};


// Direct and angular bounds for a group of arrows. "cost" bounds a sum
// divided by v. A saturated bound is never used with a positive share.
struct Charge { Z cost=0,rate=0; unsigned mask=0; };
Z direct(const Edges &s,const Geometry& g,int p,int q,bool mutual,Z lambda) {
    if (lambda==0) return 0;
    int i=e[p][q];
    Z N=g.normalBox[i].l, u=2*(N<0 ? g.len[i].l:g.len[i].h);
    Z t=N>0 ? capped(mu(lambda,u),N):large;
    if (g.v.l>0) {
        I a=arg(I(u)*I(g.v.l),I(N));
        t=min(t,capped(mu(lambda,a.h),g.v.l));
    }
    Z T[2],r[2];
    I h=s[i];
    for (int k=0;k<2;++k) {
        int j=ends[i^1][k];
        I x=s[e[p][j]],y=s[e[q][j]];
        T[k]=max(x.l+y.l-h.h,y.l);
        if (mutual) T[k]=max(T[k],x.l);
        Z m=x.l;
        for (Z l:{h.l,h.h}) for (Z a:{x.l,x.h}) for (Z b:{y.l,y.h}) {
            Z z=l+a-b;
            m=min(m,a-ceil_div(W(z)*z,4*l));
        }
        r[k]=rs(max(m,2*md(x.l,y.l)/3));
    }
    Z base=md(g.len[i].l,md(T[0],r[1])+md(T[1],r[0]));
    Z rho=rs((3*O-2*h.l+7)/8)+1;
    if (base>0) t=min(t,capped(mu(mu(4*pi.h,lambda),rho),base));
    return t;
}
Charge group(const Edges& s,const Geometry& g,int p,int q,bool mutual) {
    int i=e[p][q];
    Z l=fee_at(s[i].h).h;
    if (!l) return Charge{};
    Z bound=direct(s,g,p,q,mutual,l);
    if (mutual) {
        I a(s[i].l),z2=2*a/(I(9*O)-6*a),z=root(z2),c=root(one-z2);
        Z rate=min(rate2.h,(I(l)*arg(c,z)/arg(z*c,one+z2)).h);
        return {min(large,2*bound),rate,(1u<<p)|(1u<<q)};
    }
    I d=one-root(one-2*I(s[i].l)/3);
    Z rate=min(rate1.h,ru(l,d.l));
    if (s[e[q][ends[i^1][0]]].h<=s[i].l && s[e[q][ends[i^1][1]]].h<=s[i].l)
        rate=min(rate,rate2.h);
    return {bound,rate,1u<<q};
}
Z compensate(const Edges& s,const Geometry& g,int mode) {
    if (mode<0) return 0;
    Charge h[3];
    h[0]=group(s,g,0,1,true);
    if (mode==1) h[1]=group(s,g,2,3,true);
    if (mode>=2) h[1]=group(s,g,2,0,false);
    if (mode==3) h[2]=group(s,g,3,2,false);
    if (mode==4) {
        auto a=group(s,g,3,0,false);
        h[1]={min(large,a.cost+h[1].cost),pairRate.h,1u};
    }
    if (mode==5) h[2]=group(s,g,3,1,false);
    Z best=large;
    auto tryShare=[&](Z first,int bits) {
        Z load[4]={},known=0;
        for (int k=0;k<3;++k) {
            if (!h[k].rate) continue;
            auto [w,a,mask]=h[k];
            Z room=tau.l,b=0;
            for (int j=0;j<4;++j) if (mask>>j&1u) {
                room=min(room,tau.l-load[j]);
                b+=g.ell[j];
            }
            Z x=k==0 ? first:((bits>>(k-1)&1) ? min(O,rd(room,a)):0);
            CHECK(0<=x && x<=O);
            if (x<O && w==large) return;
            Z share=mu(x,a);
            if (share>room) return;
            for (int j=0;j<4;++j) if (mask>>j&1u) load[j]+=share;
            known+=mu(O-x,w)+mu(share,b);
        }
        Z m=*std::max_element(load,load+4);
        CHECK(m<=tau.l && g.total>=g.sum);
        best=min(best,known+mu(m,g.total-g.sum));
    };
    for (int bits=0;bits<(h[2].rate?4:h[1].rate?2:1);++bits) {
        tryShare(0,bits);
        tryShare(O,bits);
        for (int k:{1,2}) if ((h[0].mask&h[k].mask) && h[0].rate+h[k].rate>tau.l)
            tryShare(rd(tau.l-h[k].rate,h[0].rate),bits);
    }
    return best;
}


// Mode -2 has B at vertex 3 only, with s01 <= s02 <= s12.
// Modes -1,...,5 have B at 0,1. Root and order tests are inclusive.
bool reduce(Edges &s,int mode,bool outside) {
    auto order=[&](int i,int j) {
        s[i].h=min(s[i].h,s[j].h);
        s[j].l=max(s[j].l,s[i].l);
    };
    for (int pass=0;pass<3;++pass) {
        if (mode==-2) { order(0,2); order(2,5); }
        else {
            if (mode>=0) for (int k=1;k<6;++k) order(0,k);
            for (int k:{3,4,5}) order(2,k);
            if (mode==1) order(1,2);
            if (mode>=2) order(2,1);
            if (mode>=3) {
                int i=e[3][mode==3 ? 2:mode-4];
                for (int k:star[3]) order(i,k);
            }
        }
        Z sum=0;
        for (I a:s) {
            CHECK(a.l>=O/1024 && a.h<=3*O/2);
            if (a.l>a.h) return false;
            sum+=a.l;
        }
        if (sum>6*O) return false;
        if (pass==0 && s[0].l<O/8) for (auto& t:star) for (int k=0;k<3;++k) {
            I &h=s[t[k]^1];
            I a=root(s[t[(k+1)%3]^1]),b=root(s[t[(k+2)%3]^1]);
            h.l=max(h.l,sq(a-b).l);
            h.h=min(h.h,sq(a+b).h);
            if (h.l>h.h) return false;
        }
    }
    // Discard a box in the no-A calculation only if every feasible 012
    // is certainly strong at q=459/1000.
    if (outside && s[0].l>=3*O/4 && s[5].h<=42*O/32) {
        I x(s[0].l),y(s[2].l),z(s[5].h);
        if ((1000*z-459*(I(two)+(x+y-z)/root(x*y))).h<0) return false;
    }
    return true;
}
bool feasibleFaces(const Edges& s) {
    for (auto& t:star) {
        I a=s[t[0]^1],b=s[t[1]^1],c=s[t[2]^1];
        if (3*area16(a,b,c).h<8*md(md(a.l,b.l),c.l)) return false;
    }
    return true;
}
struct Tree {
    Count c;
    int mode;
    bool outside;
    Z target;
    bool optional(int j) const {
        return (mode>=-1 && mode<=0 && j>=2) || (mode==2 && j==3);
    }
    int test(const Edges& s,const Plane& p,Z width) const {
        Geometry g;
        if (!g.enclose(s,mode>=0)) return 0;
        bool X=mode==-2;
        if (!X) g.total=max(g.total,tangent(s,p,false));
        Z fee=compensate(s,g,mode);
        if (fee==large) return -1;
        Z first=md(tau.l,g.total);
        if (X) for (int j=0;j<3;++j) first+=md(loss.l-gammaB.h,g.ell[j]);
        Z aim=target+fee;
        if (first>aim) return 1;
        if (width>O/2) return -1;
        Z second=g.total;
        if (X) second=max(g.total+md(gammaB.l,g.ell[3]),tangent(s,p,true));
        if ((X?second:mu(O+gammaB.h,g.total))<=aim) return -1;
        int rounds=width<=O/16 ? 3:2;
        for (int k=0;k<rounds;++k) {
            Z a=first,b=second;
            bool ok=true;
            for (int j=X?3:0;j<4;++j) {
                Clip t(s,j,k);
                Z h=t.high;
                if (t.low<large) h=max(h,g.ell[j]-t.low);
                else ok=false;
                Z gain=md(loss.l,h);
                if (optional(j)) gain=min(gain,md(loss.l-gammaB.h,g.ell[j]));
                a+=gain;
                Z z=(X ? 0:md(gammaB.l,g.ell[j]))-mu(loss.h,t.low);
                b+=optional(j) ? min(Z(0),z):z;
            }
            if (a>aim) return 2;
            if (ok && b>aim) return 3;
        }
        return -1;
    }
    void visit(Edges s,int depth) {
        c.enter(depth);
        if (!reduce(s,mode,outside)) { ++c.leaves[0]; return; }
        const Plane p(s);
        if (!p.contract(s) || !feasibleFaces(s)) { ++c.leaves[0]; return; }
        Z width=0;
        int index=0;
        for (int i=0;i<6;++i)
            if (s[i].h-s[i].l>width) { width=s[i].h-s[i].l; index=i; }
        int done=test(s,p,width);
        if (done>=0) { ++c.leaves[done]; return; }
        if (depth>=132 || width<2) {
            std::fprintf(stderr,"unresolved mode %d, outside %d, depth %d\n",mode,int(outside),depth);
            for (auto v:s) std::fprintf(stderr,"[%lld,%lld] ",(long long)v.l,(long long)v.h);
            std::fputc('\n',stderr);
            fail(__LINE__);
        }
        Z h=mid(s[index]);
        if (mode==-2 && s[index].l<3*O/4 && s[index].h>3*O/4) h=3*O/4;
        if (s[0].l<O/8) {
            Z score=0;
            for (int i=0;i<6;++i) if (s[i].h-s[i].l>1) {
                Z u=rd(s[i].h-s[i].l,rs(s[i].l+O/64));
                if (u>score) { score=u; index=i; }
            }
            I a=s[index];
            h=std::clamp(rs(md(a.l,a.h)),a.l+1,a.h-1);
        }
        CHECK(s[index].l<h && h<s[index].h);
        Edges child=s;
        child[index].h=h;
        s[index].l=h;
        visit(child,depth+1);
        visit(s,depth+1);
    }
    Tree(const char *name,int m,int gap,bool noA=false):mode(m),outside(noA) {
        CHECK(-2<=mode && mode<=5 && (!outside || mode==-2));
        target=(gB+frac(gap,1000000)).h;
        Edges s;
        const Z nonshort=frac(49,100).l;
        s.fill(I(mode<0 ? nonshort:O/1024,3*O/2));
        if (mode>=0) s[0].h=frac(49,100).h;
        if (mode==0) for (int i=1;i<6;++i) s[i].l=nonshort;
        if (mode==1) { s[1].h=frac(49,100).h; for(int i=2;i<6;i++) s[i].l=nonshort; }
        if (mode>=2) s[2].h=O/2;
        if (mode==2) for (int i:star[3]) s[i].l=nonshort;
        if (mode>=3) s[e[3][mode==3 ? 2:mode-4]].h=O/2;
        visit(s,0);
        c.report(name);
    }
};


int main() {
    init_atan();
    regular=4*sqrt2*(3*acos01(frac(1,3))-pi);
    CHECK(regular.l>3*O && regular.h<gB.l);
    CHECK(L(frac(1,100)).h<0 && fee_at(O/1024).h==0);
    CHECK((6*sq(frac(41,100))).l>O);
    Count c;
    I z(frac(1,100).l,frac(41,100).h);
    envelope(c,true,z,z,0);
    c.report("diagonal");
    Tree("M0",0,-18100);
    Tree("M1",1,-18100);
    puts("paired pass");
}
