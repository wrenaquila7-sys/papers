// Six-fan check with an integer table and free gaps.
#include "loss.h"
using namespace mix;
constexpr size_t mcap=22000000,rcap=11700000;
// After pruning a large layer, release unused storage. All arrays are
// indexed in creation order, so moving them towards the front is safe.
size_t active(const Rows& rows){
    size_t n=0;
    for(const auto&r:rows)n+=popcount(r.pos.bits);
    return n;
}
void compact(Rows& rows){
    if(pool.capacity()<2000000)return;
    size_t n=active(rows);
    if(4*n>pool.capacity())return;
    size_t k=0;
    for(auto&r:rows){
        size_t q=k;
        for(uint32_t b=r.pos.bits;b;b&=b-1){
            uint32_t bit=b&-b;
            assert(r.orig&bit);
            size_t p=r.first+popcount(r.orig&(bit-1));
            assert(k<=p&&p<pool.size());
            pool[k++]=pool[p];
        }
        r.first=q;r.orig=r.pos.bits;
    }
    assert(k==n);
    pool.erase(pool.begin()+k,pool.end());
    pool.shrink_to_fit();
    rows.shrink_to_fit();
}
struct Trial{
    long long total=0,count=0,terms=0;
    int initial,initialH;
    Z zlim;
    bool solve(I axis,int n,int h,const Cells* candidates=nullptr,int depth=0){
        assert(axis.l>=rat(707,1000)&&axis.h<=rup(990,1000)&&axis.l<axis.h);
        Rows rows;
        int A=1,B=1;
        if(!depth){initial=n;initialH=h;}
        for(int layer=0;layer<=10;layer++){
            assert(n%2==0&&n<=8192&&h<=2048);
            Mesh m(n,h,axis);
            Cells prev;
            bool root=!layer&&!depth;
            if(root)zlim=m.zlim;
            assert(zlim>=m.zlim);
            m.zlim=zlim;
            if(root)prev=m.first();
            else if(!layer){
                assert(candidates);
                prev=*candidates;
            }
            else{
                prev.reserve(rows.size());
                for(auto&r:rows)prev.push_back(r.pos);
            }
            size_t ct=0;
            for(auto &p:prev)ct+=popcount(p.bits);
            int mult=A*A*A*B*B;
            printf("N %d H %d parents %zu links %zu children %d time %.2f\n",n,h,prev.size(),ct,mult,elapsed());fflush(stdout);
            Rows().swap(rows);
            vector<Packed>().swap(pool);
            rows.reserve(min(prev.size()*mult,root?size_t(700000):rcap));
            pool.reserve(min(ct*mult,root?size_t(6000000):mcap));
            for(auto &s:prev){
                for(int i=0;i<A;i++)for(int j=0;j<A;j++)for(int k=0;k<A;k++){
                    int x=s.a.h*A+i,y=s.b.h*A+j;
                    int e=1+i+j+A*(s.e-1)-k;
                    if(e<0||e>2*min(x,y)+3)continue;
                    for(int u=0;u<B;u++)for(int v=0;v<B;v++){
                        Cell p({x,s.a.z*B+u},{y,s.b.z*B+v},e,s.bits);
                        total++;
                        Wedge w;
                        if(!m.step(p,w))continue;
                        if(w.flat)p.bits&=1u<<16;
                        if(!p.bits)continue;
                        if(rows.size()>=rows.capacity()||pool.size()+popcount(p.bits)>pool.capacity()){
                            printf("memory cap at %zu cells %zu flags\n",rows.size(),pool.size());return false;
                        }
                        uint32_t mask=maskset(p.bits);
                        if(!w.flat && (mask>>1)){
                            mask &= w.allowed();
                            p.bits &= links(mask);
                            if(!p.bits)continue;
                        }
                        Matrix costs;
                        w.lower(mask,costs);
                        w.improve(costs,p.bits,p.e);
                        rows.emplace_back(p,costs);
                    }
                }
            }
            Cells().swap(prev);
            printf("computed %zu links %zu time %.2f\n",rows.size(),pool.size(),elapsed());fflush(stdout);
            count+=rows.size();terms+=pool.size();
            vector<int> passes;
            if(root)passes={6};
            else if(n==initial)passes={6};
            else if(A==1)passes={6,3,1,-1,0};
            else if(layer==2&&!depth)passes={6,2};
            else passes={7,3,1,-1,0};
            for(int d:passes){
                if(rows.empty())return true;
                if(d==-1&&(active(rows)<1050000||h<22||n>=265))continue;
                if(!d && (active(rows)>1110000||n<=initial))break;
                
                
                prune(rows,n,h,d);
                compact(rows);
                if(d<=3&&active(rows)>8500000)break;
                
            }
            if(rows.empty())return true;
            size_t bit=0;
            for(auto&r:rows)bit+=popcount(r.pos.bits);
            // Once the angle grids are fine, split the axis instead.
            // Keep the same height scale, all cells alive at either end,
            // and both children closed at their common endpoint.
            bool fine=n>=4*initial && h>=3*initialH;
            bool finer=n>=8*initial && h>=4*initialH;
            bool big=8*bit>mcap || 8*rows.size()>rcap;
            if(depth<4 && ((fine&&axis.h-axis.l>rat(45,10000))||
                     (finer&&axis.h-axis.l>rat(205,100000))||
                     (n>=16*initial && axis.h-axis.l>rat(1501,1000000))||
                     (big&&n>=3*initial&&axis.h-axis.l>rat(20,10000)))){
                Z mid=axis.l+(axis.h-axis.l)/2;
                printf("axis split %ld %ld %ld depth %d\n",long(axis.l),long(mid),long(axis.h),depth);
                Cells child;
                child.reserve(rows.size());
                for(auto&r:rows)child.push_back(r.pos);
                Rows().swap(rows);
                vector<Packed>().swap(pool);
                return solve(I(axis.l,mid),n,h,&child,depth+1)
                    && solve(I(mid,axis.h),n,h,&child,depth+1);
            }
            A=B=2;
            if(root||32*bit>3700000||32*rows.size()>rcap){
                if(root||8*h<n||bit*8>mcap||rows.size()*8>rcap)A=1;
                else B=1;
            }
            n*=A;h*=B;
        }
        return false;
    }
};
int main(int argc,char**argv){
    startup();
    assert(argc==5);
    int u=atoi(argv[1]),v=atoi(argv[2]),n=atoi(argv[3]),h=atoi(argv[4]);
    assert(707000<=u&&u<v&&v<=769000&&n>=24&&n<=200&&n%2==0&&h>=6&&h<=80);
    printf("axis %d %d millionths n %d h %d goal %d\n",u,v,n,h,goal);fflush(stdout);
    puts("activity");fflush(stdout);
    Trial run;
    bool done=run.solve(I(rat(u,1000000),rup(v,1000000)),n,h);
    printf("%s axis %d %d visits %lld wedges %lld links %lld sec %.2f\n",done?"PASS":"INCOMPLETE",u,v,run.total,run.count,run.terms,elapsed());
    return !done;
}
