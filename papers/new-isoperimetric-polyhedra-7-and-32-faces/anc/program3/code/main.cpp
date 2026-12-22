// Subdivide the whole triangular prism. No symmetry pruning, floating
// feasibility filters, or sampled conclusions. A set bit of mask means
// that inequality still needs proof on this particular prism.
#include "interval.hpp"
#include "frozen.hpp"
#include "tables.hpp"
#include "shape.hpp"
#include "local.hpp"
#include <string_view>
#include <vector>
#include <ctime>
#include <unistd.h>
#include <sys/resource.h>

struct Triangle {
    int i[3]; // (i[j]+[0,1])/n, in units of pi, sliced by sum = 1
    unsigned mask;
};
constexpr int limit=20;
struct Counts {
    uint64_t tested=0, positive=0, local=0, split=0, open=0;
    double least=1;
};
Counts count_at[limit+1][4];
struct Cache {
    int tag=-1;  // radius index at this resolution
    Terms entry;
};
std::vector<Cache> memo[limit+1];
uint64_t evaluations[limit+1]={};
I constant[4], eps;
double threshold[4]{};

struct Layer {
    int level,j,n;
    I r,mid,dr,da;
    Layer(int k,int index):level(k),j(index),n(1<<k){
        r=R_CUT*I(j,j+1)/n;
        dr=R_CUT/(2*n);
        mid=(2*j+1)*dr;
        da=PI/(2*n);
        if(memo[k].empty()) memo[k].resize(n);
    }
    const Terms& piece(int a) const {
        REQUIRE(0<=a && a<n);
        Cache &c=memo[level][a];
        if(c.tag!=j){
            ++evaluations[level];
            c.entry=enclose(r,mid,dr,angle_range(a,n),endpoint(2*a+1,2*n),da);
            c.tag=j;
        }
        return c.entry;
    }
    bool in_local(const Triangle &t) const{
        if(!r.inside(near_r)) return false;
        for(int a=0;a<3;a++){
            I angle=da*I(2*t.i[a],2*t.i[a]+2);
            if(!angle.inside(a==0 ? near_A : near_B)) return false;
        }
        return true;
    }

    double bound(int k,const Triangle &t,bool up,const Terms* const sides[]) const{
        // v encloses the value at the centre of the PRODUCT of the intervals,
        // which need not lie on the simplex. Its separated extension uses
        // sum a_i=pi only in the constant term. The linear term for L
        // corners is -eps*a_i. e counts the L endpoints opposite i.
        I v=constant[k], radial, d[3];
        for(int i=0;i<3;i++){
            int l=(k==3 || (k==1 && i==0) || (k==2 && i!=0));
            const Piece &p=sides[i]->by_edge[k-l];
            v=v+p.v;
            radial=radial+p.r;
            I a=p.a;
            if(l){
                v=v-eps*((2*t.i[i]+1)*da);
                a=a-eps;
            }
            d[i]=da*a;
        }
        double val=add_dn(v.l,-(dr*radial).mag());
        // For ANY choice of derivatives the affine minimum over the
        // triangular section occurs at one of these three vertices.
        double change=std::numeric_limits<double>::infinity();
        for(int i=0;i<3;i++){
            I w=d[i]-d[(i+1)%3]-d[(i+2)%3];
            change=std::min(change,up ? w.l : -w.h);
        }
        return add_dn(val,change);
    }
};

void visit(int level,int index,const std::vector<Triangle> &triangles){
    Layer box(level,index);
    std::vector<Triangle> children;
    for(Triangle t:triangles){
        int s=box.n-t.i[0]-t.i[1]-t.i[2];
        REQUIRE(s==1 || s==2);
        bool up=(s==1);  // vertices have one high coordinate, else one low
        const Terms *sides[3]={&box.piece(t.i[0]),&box.piece(t.i[1]),&box.piece(t.i[2])};
        for(int k=0;k<4;k++){
            if(!(t.mask&(1u<<k))) continue;
            Counts &c=count_at[level][k];
            c.tested++;
            if(k==1 && box.in_local(t)){
                c.local++;
            } else {
                double val=box.bound(k,t,up,sides);
                REQUIRE(std::isfinite(val));
                if(val>threshold[k]){
                    c.positive++;
                    c.least=std::min(c.least,val);
                } else if(level<limit){
                    c.split++;
                    continue;
                } else {
                    if(!c.open) std::printf("unresolved k=%d level=%d r=%d angles=%d %d %d\n",
                              k,level,index,t.i[0],t.i[1],t.i[2]);
                    c.open++;
                }
            }
            t.mask &= ~(1u<<k);
        }
        if(!t.mask) continue;
        // Midpoint subdivision of the triangle, then use the entire list
        // once in each half of the r interval. 'm' denotes the centre child.
        Triangle m=t;
        for(int a=0;a<3;a++) m.i[a]=2*t.i[a]+(up ? 0 : 1);
        children.push_back(m);
        for(int a=0;a<3;a++){
            Triangle corner=m;
            corner.i[a]+=up ? 1 : -1;
            children.push_back(corner);
        }
    }
    if(!children.empty()){
        visit(level+1,2*index,children);
        visit(level+1,2*index+1,children);
    }
}

// Demonstrate why margins_LP is metadata, using an actual triangle
// strictly below the cap. The exact cutoff comparison is in prepare.py.
void margin_example(){
    int index[3]={3807,25101,3860};
    REQUIRE(index[0]+index[1]+index[2]==32768);
    I v=constant[2];
    for(int i=0;i<3;i++){
        Trig w=endpoint(index[i],32768);
        Terms z=enclose(EXAMPLE_R,EXAMPLE_R,0,w,w,0);
        int l=(i!=0);
        v=v+z.by_edge[2-l].v-l*eps*PI*index[i]/32768;
    }
    show("k=2 example slack",v);
    REQUIRE(v.l>div_up(4971,1000000000) && v.h<div_dn(4972,1000000000));
}

int main(int argc,char **argv){
    setvbuf(stdout,nullptr,_IOLBF,0);
    rlimit lim{};
    REQUIRE(getrlimit(RLIMIT_AS,&lim)==0);
    std::printf("pid=%d nice=%d AS limit=%llu bytes\n",int(getpid()),getpriority(PRIO_PROCESS,0),
                (unsigned long long)lim.rlim_cur);
    begin_intervals();
#ifdef PADDED
    std::puts("round to nearest plus outward neighbours");
#else
    std::puts("SSE2 directed rounding");
#endif
    REQUIRE(argc==1 || (argc==2 && std::string_view(argv[1])=="--margin"));
    if(argc==2){
        for(int k=0;k<=3;++k) threshold[k]=(k==1) ? div_up(1,1000000000) : div_up(49,10000000);
        std::puts("Strict leaf targets: 4.9e-6 for k=0,2,3 and 1e-9 for k=1 outside local leaves");
    }
    local_proof();
    show("r upper cut",R_CUT);
    eps=L5-L6;
    for(int k=0;k<=3;k++)
        constant[k]=k*PI*(2*L5/5-L6/3)-MSTAR-(k-1)*KAPPA/5;
    if(argc==2) margin_example();
    std::puts("Starting full prism");
    visit(0,0,{{{0,0,0},15}});
    audit_mode();
    bool ok=true;
    for(int k=0;k<4;k++){
        std::printf("k=%d   depth   tested   strict   local   split   unresolved\n",k);
        Counts total;
        uint64_t expected=1;
        for(int z=0;z<=limit;z++){
            const Counts &c=count_at[z][k];
            REQUIRE(c.tested==expected && c.tested==c.positive+c.local+c.split+c.open);
            expected=8*c.split;
            if(!c.tested) continue;
            std::printf("%11d %10lu %9lu %7lu %7lu %7lu\n",
                         z,c.tested,c.positive,c.local,c.split,c.open);
            total.tested+=c.tested; total.positive+=c.positive;
            total.local+=c.local; total.split+=c.split; total.open+=c.open;
            total.least=std::min(total.least,c.least);
        }
        REQUIRE(!expected && total.tested==1+8*total.split);
        REQUIRE((k==1)==(total.local>0));
        std::printf("TOTAL k=%d tested=%lu strict=%lu local=%lu split=%lu open=%lu"
                    " least_strict=%a\n",k,total.tested,total.positive,total.local,
                    total.split,total.open,total.least);
        if(total.open) ok=false;
    }
    uint64_t n=0;
    for(auto a:evaluations) n+=a;
    std::printf("%lu distinct radius-angle boxes, %.3f CPU seconds\n",
                n,double(std::clock())/CLOCKS_PER_SEC);
    audit_mode();
    std::puts(ok ? "PASS full domain, exact geometric constants" : "INCOMPLETE");
    return ok ? 0 : 1;
}
