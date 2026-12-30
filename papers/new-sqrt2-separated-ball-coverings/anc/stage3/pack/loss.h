#pragma once
#include "links.h"
namespace mix {
using Rows=vector<Sample>;
struct Graph {
    int N,H,den,n,bands,span,wlo,offset;
    vector<Pos> xy;
    vector<int> mark,width,first,node,rev;
    int key(Pos v)const{
        int z=abs(v.z);
        int t=(z+den/2)/den;
        if(v.z<0)t=-t;
        return (2*H+1)*v.h+H+t;
    }
    int id(Pos v,int b)const{
        int i=node[key(v)*4+b];
        assert(i>=0);return i;
    }
    // Mode 0 works with uncompressed node IDs, to discover used nodes.
    // Mode 1 builds minima. Mode 2 updates the retained corner masks.
    template<int Mode,typename F>
    void corners(const Sample& s,F f)const{
        int a[6][4],b[6][4];
        for(int j=0;j<6;j++){
            int u=4*key(s.pos.a.vertex(j)),v=4*key(s.pos.b.vertex(j));
            for(int x=0;x<4;x++){
                a[j][x]=Mode?node[u+x]:u+x;
                b[j][x]=Mode?node[v+x]:v+x;
            }
        }
        int d=s.pos.e-1;
        for(uint32_t l=s.pos.bits;l;l&=l-1){
            int r=countr_zero(l),x=r/4%4,y=r%4;
            int off=s.first+popcount(s.orig&((1u<<r)-1));
            auto &pack=pool[off];
            uint64_t old=pack.live[offset/32],next=0;
            if(!old)continue;
            auto val=[&](int j){return Mode?pack.get(offset+j):0;};
            auto send=[&](int index,int u,int v,int e,int c){
                if(!(old>>index&1))return;
                if constexpr(Mode==2){
                    if(f(a[u][x],b[v][y],e,c,r))next|=uint64_t(1)<<index;
                }else f(a[u][x],b[v][y],e,c,r);
            };
            for(uint32_t w=uint32_t(old);w;w&=w-1){
                int j=countr_zero(w),u=j>>1&1,v=j>>3&1;
                int e=d+u+v-(j&1);
                if(e>=0)send(j,2*u+3*(j>>2&1),2*v+3*(j>>4),e,val(j));
            }
            if(d==0||d==-1){
                for(int l0=0;l0<4;l0++){
                    int j=4*(l0&1)+16*(l0>>1),index=32+3*l0;
                    int u=3*(l0&1),v=3*(l0>>1);
                    auto avg=[&](int k,int m){return (val(j+k)+val(j+m))>>1;};
                    int g=(-d)*8,h=(-d)*2;
                    send(index,  u+1,v-2*d,0,avg(g,g+3));
                    send(index+1,u-2*d,v+1,0,avg(h,h+9));
                    send(index+2,u+1,v+1,0,avg(1+d,11+d));
                }
            }
            if constexpr(Mode==2)pack.live[offset/32]=next;
        }
    }
    // One block per undirected node pair. Pairs related by reflection use
    // exactly the same block. Each block holds one minimum per loss index.
    struct Arc {int u,v,e,c,cap,active;};
    struct Dst {int v,e,c,active,arc;};
    struct Index {
        vector<int> full;
        unordered_map<int,int> thin;
        int side=0;
        int key(int pair)const{
            int x=pair/side,y=pair%side;
            if(y>x)swap(x,y);
            return x*(x+1)/2+y;
        }
        void assign(int n){
            side=n;
            size_t cells=size_t(n)*(n+1)/2;
            if(cells<=125000000)full.assign(cells,-1);
            else thin.reserve(800000);
        }
        int& operator[](int i){
            if(!full.empty())return full[key(i)];
            return thin.try_emplace(key(i),-1).first->second;
        }
        int operator[](int i)const{
            if(!full.empty())return full[key(i)];
            return thin.at(key(i));
        }
    } block;
    vector<Arc> arcs;
    vector<vector<Dst>> adj;
    void prepare(const Rows& samples){
        node.assign((N+1)*(2*H+1)*4,-1);
        bands=0;
        auto enable=[&](int i){
            int z=(i/4)%(2*H+1)-H;
            int j=i-8*z-i%4+flip(i%4);
            node[i]=0;node[j]=0;
        };
        for(auto&s:samples)corners<0>(s,[&](int i,int j,int e,int,int){
            bands=max(bands,e+1);enable(i);enable(j);
        });
        n=0;
        for(int j=0;j<int(node.size());j++)if(node[j]>=0){
            node[j]=n++;
            int h=(j/4)/(2*H+1),z=(j/4)%(2*H+1)-H;
            width.push_back(h);mark.push_back(j%4);
            xy.push_back({h,z*den});
        }
        if(n==0)return;
        assert(n<45000);
        for(int i=0;i<n;i++){
            int j=id({width[i],-xy[i].z},flip(mark[i]));
            rev.push_back(j);
        }
        for(int i=0;i<n;i++)assert(rev[rev[i]]==i);
        wlo=width[0];span=width.back()-wlo+1;
        for(int& h:width)h-=wlo;
        printf("  group %d axis %d n %d W %d E %d time %.2f\n",den,offset/32,n,span,bands,elapsed());fflush(stdout);
    }
    void build(const Rows& samples){
        prepare(samples);
        if(n==0)return;
        block.assign(n);
        vector<int> val,lo,hi;
        vector<pair<int,int>> pairs;
        for(auto&s:samples)corners<1>(s,[&](int i,int j,int e,int,int){
            assert(i>=0&&i<n&&j>=0&&j<n&&e>=0&&e<bands);
            int b=block[i*n+j];
            if(b<0){
                assert(pairs.size()<160000000);
                b=pairs.size();
                int x=rev[i],y=rev[j];
                block[i*n+j]=block[x*n+y]=b;
                lo.push_back(e);hi.push_back(e);pairs.emplace_back(i,j);
            }
            lo[b]=min(lo[b],e);hi[b]=max(hi[b],e);
        });
        int pos=0;
        for(int b=0;b<int(pairs.size());b++){
            auto [i,j]=pairs[b];int x=rev[i],y=rev[j];
            block[i*n+j]=block[x*n+y]=pos-2*lo[b];
            pos+=2*(hi[b]-lo[b]+1);
            assert(pos<=175000000);
        }
        val.assign(pos,blocked);
        for(auto&s:samples)corners<1>(s,[&](int i,int j,int e,int c,int r){
            int t=block[i*n+j]+2*e+(r!=16);assert(0<=t&&t<pos);
            val[t]=min(val[t],c);
        });
        adj.resize(n);
        long long sweeps=0,relations=0;
        int p=0;
        for(int z=0;z<int(pairs.size());z++){
            auto [i,j]=pairs[z];
            assert(p==block[i*n+j]+2*lo[z]);
            for(int e=lo[z];e<=hi[z];e++)for(int f=0;f<2;f++,p++){
                int c=val[p];
                if(c==blocked){val[p]=-1;continue;}
                assert(abs(c)<100*(K/unit));
                auto add=[&](int x,int y){
                    adj[x].push_back({y,e,c,f,int(arcs.size())});
                    if(x!=y)adj[y].push_back({x,e,c,f,int(arcs.size())});
                };
                add(i,j);
                int a=rev[i],b=rev[j];
                if(!((a==i&&b==j)||(a==j&&b==i)))add(a,b);
                val[p]=int(arcs.size());
                arcs.push_back({i,j,e,c,goal+1-c,f});
            }
        }
        for(auto& a:adj){
            relations+=a.size();
            sweeps+=a.size()*a.size();
        }
        assert(p==pos);first.swap(val);
        printf("  pairs %zu arcs %zu directed %lld sweeps %lld time %.2f\n",pairs.size(),arcs.size(),relations,sweeps,elapsed());fflush(stdout);
    }
    #ifdef TRACE
    #include "trace.inc"
    #else
    #include "path.inc"
    #include "branch.inc"
    #include "trace.inc"
    void compute(){
        if(tree)branch();
        else if(den==1 && N>=126)traced();else grouped();
    }
    #endif
    uint32_t filter(const Sample& s)const{
        uint32_t b=0;
        corners<2>(s,[&](int i,int j,int e,int c,int m){
            int t=first[block[i*n+j]+2*e+(m!=16)];assert(t>=0);
            if(arcs[t].cap+c>goal)return false;
            b|=1u<<m;return true;
        });
        return b;
    }
    bool tree,extra;
    Graph(int g,int h,int d,int end):N(g),H(h),den(max(1,d)),offset(32*end),tree(d==0),extra(d==-1){}
};
void prune(Rows& rows,int N,int H,int d){
    vector<uint32_t> alive(rows.size());
    for(int e=0;e<2;e++){
        Graph g(N,H,d,e);
        g.build(rows);
        if(!g.n)continue;
        g.compute();
        for(size_t j=0;j<rows.size();j++)alive[j]|=g.filter(rows[j]);
    }
    size_t left=0;
    long long bits=0;
    vector<int>hist;
    for(size_t j=0;j<rows.size();j++){
        auto &r=rows[j];
        uint32_t f=alive[j];
        if(!f)continue;
        bits+=popcount(f);
        if(size_t(r.pos.e)>=hist.size())hist.resize(r.pos.e+1);
        hist[r.pos.e]++;
        r.pos.bits=f;
        rows[left++]=r;
    }
    rows.erase(rows.begin()+left,rows.end());
    printf("  cells %zu links %lld byE",left,bits);
    for(int k:hist)printf(" %d",k);
    printf(" sec %.2f\n",elapsed());fflush(stdout);
}
}
