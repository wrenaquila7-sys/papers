#pragma once
#include "shape.h"
#include <map>
#include <set>
#include <unordered_map>
namespace mix {
double elapsed(){return double(clock())/CLOCKS_PER_SEC;}
struct Pos{
    int h,z;
    auto operator<=>(const Pos&)const=default;
    Pos vertex(int j)const{return {2*h+(j%3),z+(j/3)};}
    Pos child(int j)const{return {2*h+(j&1),2*z+(j>>1)};}
};
struct Cell{
    Pos a,b;
    uint32_t bits;
    int e;
    Cell(Pos a,Pos b,int e,uint32_t bits=131071):a(a),b(b),bits(bits),e(e){}
};
uint32_t maskset(uint32_t bits){
    uint32_t m=0;
    for(int j=0;j<32;j++)if(bits>>marks[j*2].link&1)m|=1u<<j;
    return m;
}
uint32_t links(uint32_t m){
    uint32_t y=0;
    while(m){y|=1u<<marks[2*countr_zero(m)].link;m&=m-1;}
    return y;
}
using Cells=vector<Cell>;
struct Mesh{
    int N,H;
    Axis x;
    Z zlim,hlim,tmin,tmax;
    vector<Z> cap;
    map<Pos,Spoke> l,r;
    Mesh(int n,int h,I a):N(n),H(h),x(a){
        zlim=rt(pt(K)-pt(a.l)*pt(a.l)).h;
        hlim=anglePt(rt(pt(K)-pt(a.h)*pt(a.h)).l,K).h;
        tmin=rat(1,1000);
        if((pt(a.l)*pt(a.l)).l>K/2){
            I q=rt(pt(K)-divpos(pt(K/2),pt(a.l)*pt(a.l)));
            I v=rt(pt(K/2))+rt(pt(K)-pt(a.l)*pt(a.l));
            tmin=max(tmin,2*anglePt(v.h,q.l).l);
        }
        tmax=2*(PI+1)-5*tmin;
        // Maximum absolute height at the lower width of each cell.
        // Bound it over sixteen closed subintervals of the axis.
        cap.assign(N/2,-1);
        constexpr int parts=16;
        auto point=[&](int i){return a.l+(a.h-a.l)*i/parts;};
        for(int i=0;i<N/2;i++){
            I h0=fracpi(i,N);
            if(h0.l>hlim)continue;
            I C(sincosPt(h0.h).second.l,sincosPt(h0.l).second.h);
            for(int j=0;j<parts;j++){
                I u(point(j),point(j+1)),R=pt(K)-u*u;
                I d=rt(R)*C,q=R*(pt(K)-C*C);
                I z=divpos(d*rt(pt(K)-pt(2*K)*q)-u*q,pt(K)-q);
                cap[i]=max(cap[i],z.h);
            }
        }
    }
    bool possible(Pos p)const{
        assert(p.h>=0&&p.h<N/2&&p.z>=-H&&p.z<H);
        return Z(max(p.z,-1-p.z))*zlim<=cap[p.h]*H;
    }
    J width(int j,int i)const{return var(j,fracpi(2*i+1,2*N),fracpi(1,2*N));}
    J height(int j,int i)const{return var(j,pt(zlim)*frac(2*i+1,2*H),pt(zlim)*frac(1,2*H));}
    const Spoke& get(Pos p,int j){
        auto &line=j==1?l:r;
        auto it=line.find(p);
        if(it!=line.end())return it->second;
        return line.try_emplace(p,x,width(j,p.h),height(j+1,p.z)).first->second;
    }
    Cells first(){
        Cells c;
        vector<Pos> pts;
        for(int i=0;i<N/2;i++)for(int j=-H;j<H;j++){
            if(fracpi(i,N).l>hlim)continue;
            Pos a{i,j};
            if(possible(a)&&get(a,1).ok)pts.push_back(a);
        }
        for(auto a:pts)for(auto b:pts){
            if(a>b||a.z+b.z+1<0)continue;
            if(a.h<b.h&&a.z+b.z+1==0&&a.z<0)continue;
            // gap base a.h+b.h+1-i. Allow up to h+g including equality.
            for(int i=0;i<=2*min(a.h,b.h)+3;i++){
                int t=a.h+b.h+1-i;
                if(fracpi(t+1,N).h<tmin)break;
                if(fracpi(t,N).l>tmax)continue;
                c.emplace_back(a,b,i);
            }
        }
        return c;
    }
    bool step(const Cell &p,Wedge& w){
        if(!possible(p.a)||!possible(p.b))return false;
        auto &a=get(p.a,1),&b=get(p.b,3);
        J t=width(0,p.a.h+p.b.h+1-p.e);
        if(t.hi()<tmin||t.lo()>tmax)return false;
        if((p.a.z<0)==(p.b.z<0)&&t.hi()<rat(883,1000))return false;
        auto range=[&](Pos u){
            Z l=max(u.z,-1-u.z);
            I h=hull(pt(zlim)*frac(l,H),pt(zlim)*frac(l+1,H));
            h.h=min(h.h,cap[u.h]);return u.z<0?-h:h;
        };
        I za=range(p.a),zb=range(p.b);
        if(t.hi()<=rat(19,100)){
            if(za.norm()<rat(6785,10000)||zb.norm()<rat(6785,10000))return false;
            if(fracpi(p.a.h+p.b.h,N).l>rup(286,1000))return false;
        }
        if(t.hi()<=rat(1,10)){
            if(za.norm()<rat(6995,10000)||zb.norm()<rat(6995,10000))return false;
            if(fracpi(p.a.h+p.b.h,N).l>rup(150,1000))return false;
        }
        if(t.hi()<K){
            auto clampR=[&](const Spoke &s,I z){
                Z v=max(Z(0),max(z.l,-z.h));
                Z rmax=x.rho.hi()+rt(pt(K)-pt(v)*pt(v)).h;
                Z rmin=rt(pt(2*K)-pt(x.a.hi()-v)*pt(x.a.hi()-v)).l;
                Z l=max(s.r.lo(),rmin),h=min(s.r.hi(),rmax);
                return I(l,max(l,h));
            };
            I r=clampR(a,za),s=clampR(b,zb);
            Z dh=(za-zb).norm(),c=sincosPt(t.hi()).second.l;
            Z q=0;
            for(Z u:{r.l,r.h})for(Z v:{s.l,s.h})
                q=max(q,(pt(u)*pt(u)+pt(v)*pt(v)-pt(2*c)*pt(u)*pt(v)+pt(dh)*pt(dh)).h);
            if(q<2*K)return false;
        }
        return wedge(x,a,b,t,w);
    }
};
// The cost table is sparse in the pairs of marks at all but the initial level.
// The pooled arrays are immutable during a sequence of pruning passes.
// Store 32 lower costs at each endpoint. Use integer downward quantization.
static_assert(D==6);
struct Packed {
    uint64_t live[2]={UINT64_MAX,UINT64_MAX};
    int base,shift;
    uint16_t value[64];
    Packed(const Costs& m){
        auto [a,b]=minmax_element(m.begin(),m.end());
        assert(*a>-100*(K/unit)&&*b<100*(K/unit));
        base=*a;
        shift=0;
        while(((*b-base)>>shift)>65535)shift++;
        assert(shift<=14);
        for(int i=0;i<64;i++)value[i]=(m[i]-base)>>shift;
    }
    int get(int j)const{return base+(int(value[j])<<shift);}
};
vector<Packed> pool;
struct Sample{
    Cell pos;
    uint32_t first,orig;
    Sample(Cell c,const Matrix& m):pos(c),first(pool.size()),orig(pos.bits){
        for(uint32_t t=orig;t;t&=t-1)pool.emplace_back(m[countr_zero(t)]);
    }
};
int flip(int j){return (j>>1)+2*(j&1);}
}
