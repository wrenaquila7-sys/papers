#pragma once
#include "shape.h"
#include <map>
#include <set>
#include <unordered_map>
namespace mix {
int baseQ,baseN;
int shiftQ(int n){assert(n%baseN==0);return baseQ*(n/baseN);}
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
using Cells=vector<Cell>;
struct Mesh{
    int N,H;
    Axis x;
    Z zlim,hlim;
    vector<Z> cap;
    map<Pos,Spoke> l,r;
    Mesh(int n,int h,I a):N(n),H(h),x(a){
        zlim=rt(pt(K)-pt(a.l)*pt(a.l)).h;
        hlim=anglePt(rt(pt(K)-pt(a.h)*pt(a.h)).l,K).h;
        // Maximum absolute height at the lower width of each cell.
        // Bound it over sixteen closed subintervals of the axis.
        cap.assign(N/2,-1);
        constexpr int parts=16;
        auto point=[&](int i){return a.l+(a.h-a.l)*i/parts;};
        for(int i=0;i<N/2;i++){
            I h0=fracpi(8*i+shiftQ(N),8*N);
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
    J width(int j,int i)const{return var(j,fracpi(8*i+4+(j==0?2:1)*shiftQ(N),8*N),fracpi(1,2*N));}
    J height(int j,int i)const{return var(j,pt(zlim)*frac(2*i+1,2*H),pt(zlim)*frac(1,2*H));}
    const Spoke& get(Pos p,int j){
        auto &line=j==1?l:r;
        auto it=line.find(p);
        if(it!=line.end())return it->second;
        return line.try_emplace(p,x,width(j,p.h),height(j+1,p.z)).first->second;
    }
    Cells first(){
        assert(3*hlim+fracpi(shiftQ(N),8*N).h<PI);
        Cells c;
        vector<Pos> pts;
        for(int i=0;i<N/2;i++)for(int j=-H;j<H;j++){
            if(fracpi(8*i+shiftQ(N),8*N).l>hlim)continue;
            Pos a{i,j};
            if(possible(a)&&get(a,1).ok)pts.push_back(a);
        }
        for(auto a:pts)for(auto b:pts){
            if(a>b||a.z+b.z+1<0)continue;
            if(a.h<b.h&&a.z+b.z+1==0&&a.z<0)continue;
            // gap base a.h+b.h+1-i. Allow up to h+g including equality.
            for(int i=0;i<=2*min(a.h,b.h)+3+shiftQ(N)/4;i++){
                int t=a.h+b.h+1-i;
                if(fracpi(8*(t+1)+2*shiftQ(N),8*N).h<rat(19,100))break;
                c.emplace_back(a,b,i);
            }
        }
        return c;
    }
    bool step(const Cell &p,Wedge& w){
        if(!possible(p.a)||!possible(p.b))return false;
        auto &a=get(p.a,1),&b=get(p.b,3);
        J t=width(0,p.a.h+p.b.h+1-p.e);
        if(t.hi()<rat(19,100))return false;
        if(t.hi()+fracpi(8*(p.a.h+p.b.h+2)+2*shiftQ(N),8*N).h+4*hlim<2*PI)return false;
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
