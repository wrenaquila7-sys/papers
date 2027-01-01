// C8f local verifier, one process per engine/kind, one request per line.
// No external box bounds: obtain each subtree by replaying root-to-path splits.
#include <bit>
#include <climits>
#include <cstdint>
#include <limits>
#include <sstream>
#include <utility>

#if defined(NDEBUG) || defined(__FAST_MATH__)
#error Assertions and strict arithmetic are required
#endif
#if !defined(P03_ENGINE) || !defined(P03_FAST)
#error Build with replay.py
#endif
static_assert(P03_ENGINE>=1 && P03_ENGINE<4);
static_assert(P03_FAST==0 || P03_FAST==1);
static_assert(CHAR_BIT==8 && sizeof(int)==4 && sizeof(std::int64_t)==8);
static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
static_assert(sizeof(__int128)==16 && (__int128(-3)>>1)==-2);
static_assert(-3/2==-1 && -3%2==-1 && (std::int64_t(-3)>>1)==-2);

#include "ribbon.hpp"
// Same macro scope as verifyB: define after including the base cone.
#define TightCone Ribbon
#include "solver.hpp"
#undef TightCone

namespace Proof37 {
using Aux = array<Z,17>;
Aux counters(){
    return {attempts,
        RawCap38::calls, RawCap38::passes, tries38, found38, ordered38, face38,
#if P03_ENGINE >= 2
        FlatX38::attempts, FlatX38::pass,
        Height38::calls, Height38::improved, Height38::cut, Shared38::visit, Shared38::helped,
#endif
#if P03_ENGINE == 3
        LinkVolume38::visits, LinkVolume38::changes, LinkVolume38::cuts
#endif
    };
}

// All endpoints come from this plan, including the one-unit overlap at 0.490.
Box rootBox(int id,int kind){
    assert(0<=id && id<=30);
    assert(kind==(id<=16 ? 0 : id<=25 ? 1 : id==26 ? 2 : 3));
    assert(P03_ENGINE==(id<=16 ? 3 : id==20||id==21 ? 2 : 1));
    Box b{};
    b.l.fill((Q*Domain38::sep)/1000);
    b.r.fill(3*Q/2);
    if(kind>=2){ b.l[1]=low; b.r[1]=high; }
    if(kind==3){ b.l[0]=Q/1024; b.r[0]=(Q*Domain38::sep+999)/1000; }
    if(kind!=2){
        int q=kind==0?id+15:kind==1?id-14:id-27;
        int n=kind==0?32:8;
        b.l[0]=max(b.l[0],q*Q/n);
        b.r[0]=min(b.r[0],(q+1)*Q/n);
    }
    assert(b.l[0]<b.r[0]);
    return b;
}

// The subtree counters exclude these rechecks. A path through a leaf is an error.
Box descend(int id,int kind,const string& path){
    Box b=rootBox(id,kind);
    Search ancestor{kind};
    int d=0,j=-1;
    for(char bit:path){
        assert(bit=='0'||bit=='1');
        bool ok=ancestor.leaf(b,d++,j);
        assert(!ok && j>=0 && j<6);
        (bit=='0'?b.r[j]:b.l[j])=b.x[j];
    }
    return b;
}

struct Block {
    Search s;
    Z budget;
    vector<string> pending{};
    uint64_t trace=0;
    Z label() const {return s.excluded+2*s.simple+3*s.full+4*s.tight+5*s.smooth;}
    void visit(Box b,string& path){
        if(s.nodes>=budget){pending.push_back(path);return;}
        int j=-1;
        Z old=label();
        bool leaf=s.leaf(b,int(path.size()),j);
        // Unsigned wrap in this diagnostic polynomial is intentional.
        trace *= UINT64_C(1099511628211);
        if(leaf){trace+=uint64_t(label()-old);return;}
        if(j<0 || j>=6){
          cout<<"UNRESOLVED path "<<path<<" local_node "<<s.nodes<<endl;
          exit(9);
        }
        trace+=uint64_t((2+j)*Q+b.x[j]);
        Box left=b;
        left.r[j]=b.x[j];
        b.l[j]=b.x[j];
        path.push_back('0');
        visit(left,path);
        path.back()='1';
        visit(b,path);
        path.pop_back();
    }
};

void checkRounding(){
    static_assert(prec==42 && Q==4398046511104LL);
    for(Z a:{-2*Q,-Q-1,-Q,-Q+1,Z(-1),Z(0),Z(1),Q-1,Q,Q+1,2*Q}){
        for(Z b:{-2*Q,-Q-1,-Q+1,Z(-1),Z(0),Z(1),Q-1,Q+1,2*Q}){
            W p=W(a)*b;
            assert(fm(a,b)==floorq(p,Q) && cm(a,b)==ceilq(p,Q));
            assert(W(fm(a,b))*Q<=p && p<W(fm(a,b)+1)*Q);
            assert(W(cm(a,b)-1)*Q<p && p<=W(cm(a,b))*Q);
        }
        if(a>=0){
            I r=root(one(a));
            assert(W(r.l)*r.l<=W(a)*Q && W(r.r)*r.r>=W(a)*Q && r.r-r.l<=1);
        }
    }
    assert(Q*490/1000+1==(Q*490+999)/1000);
}

// Compare all initialized, signed Q-grid prices against the independent reader.
int reportPrices(){
    checkRounding();
    initrates("C8f.tab",errorNumerator[0]);
    for(auto e:errorNumerator)cout<<e<<' ';
    cout<<endl;
    for(auto w:stationFactor)cout<<w<<' ';
    cout<<endl;
    for(int i=0;i<NS;i++){
        for(int t=0;t<18;t++)for(int j=0;j<tab.na;j++)cout<<f[i][t][j]<<' ';
        for(int k=0;k<3;k++)for(int j=0;j<tab.nf;j++)cout<<bp[i][k][j]<<' ';
    }
    cout<<endl;
    return cout?0:3;
}

int worker(int kind){
    checkRounding();
    int error=errorNumerator[kind];
    initrates("C8f.tab",error);
    pattern.init();
    initCoef(kind);
    cout<<"READY "<<DOMAIN38<<' '<<P03_ENGINE<<' '<<P03_FAST
        <<' '<<kind<<' '<<error<<' '<<gb.r<<' '<<maxcoeff<<endl;
    string line;
    while(getline(cin,line)){
        istringstream in(line);
        int id;
        Z budget;
        string path,tail;
        if(!(in>>id>>path>>budget) || (in>>tail) || budget<1 || budget>1000000000 || path.size()>113)return 2;
        if(path=="-")path.clear();
        Box b=descend(id,kind,path);
        Aux start=counters();
        Block block{{kind},budget};
        block.visit(b,path);
        Aux end=counters();
        const auto& s=block.s;
        Z open=Z(block.pending.size());
        assert(s.nodes+1==2*(s.excluded+s.simple+s.full+s.tight+s.smooth)+open);
        cout<<id<<' '<<(path.empty()?"-":path)<<' '<<s.nodes<<' '<<s.depth
            <<' '<<s.excluded<<' '<<s.simple<<' '<<s.full<<' '<<s.tight<<' '<<s.smooth
            <<' '<<block.trace;
        for(size_t i=0;i<start.size();i++)cout<<' '<<end[i]-start[i];
        for(const auto& item:block.pending)cout<<' '<<item;
        cout<<endl;
        if(!cout)return 3;
    }
    return cin.eof()?0:2;
}
}
int main(int argc,char**argv){
    if(argc==2&&string(argv[1])=="--prices")return Proof37::reportPrices();
    if(argc!=2 || string(argv[1]).size()!=1 || argv[1][0]<'0' || argv[1][0]>'3')return 2;
    return Proof37::worker(argv[1][0]-'0');
}
