// A split is a hint. Only a positive leaf verdict may discharge a box.
// Use the same fixed-point predicate as the ordinary search; implement
// navigation separately. All file I/O, scheduling and framing live in Python.
#define main p03_search_main
#include "src/worker.cpp"
#undef main

namespace Proof37::Forest {
using Pair = pair<Box,Box>;

// Unroll the three order filters without any continuous exclusion tests.
// The order of propagation in kind 0 matches the search exactly.
Pair bisect(Box b, int k, int depth, int& axis){
    assert(0<=k && k<=3 && depth>=0 && depth<=112);
    auto& l=b.l;
    auto& r=b.r;
    if(k==1){
        r[2]=min(r[2],r[5]); r[0]=min(r[0],r[2]);
        l[2]=max(l[2],l[0]); l[5]=max(l[5],l[2]);
    }else{
        r[2]=min({r[2],r[3],r[4],r[5]});
        for(int i=3;i<6;++i)l[i]=max(l[i],l[2]);
        if(k==0){
            r[0]=min({r[0],r[1],r[2]});
            l[1]=max(l[1],l[0]); l[2]=max(l[2],l[0]);
        }
    }
    int j=0;
    for(int i=0;i<6;++i){
        assert(Q/1024<=l[i] && l[i]<r[i] && r[i]<=3*Q/2);
        if(r[i]-l[i]>r[j]-l[j])j=i;
    }
    axis=j;
    Z mid=l[j]+(r[j]-l[j])/2;
    constexpr Z unit=Q/32;
    const Z snap=((mid+unit/2)/unit)*unit;
    Z t=l[j]<snap && snap<r[j] ? snap : mid;
    assert(l[j]<t && t<r[j]);
    Box left=b, right=b;
    left.r[j]=t; right.l[j]=t;
    return {left,right};
}

Box at(int id,int kind,const string& path){
    Box b=rootBox(id,kind);
    int d=0,j=-1;
    for(char bit:path){
        assert(bit=='0'||bit=='1');
        Pair c=bisect(b,kind,d++,j);
        b=bit=='0'?c.first:c.second;
    }
    return b;
}

struct Task {
    Search s;
    string bits;
    const int limit;
    const bool produce;
    int cursor=0,depth=0;
    uint64_t trace=0;
    vector<string> rest{};

    Z label() const {
        return s.excluded+2*s.simple+3*s.full+4*s.tight+5*s.smooth;
    }

    void visit(Box b,string& path){
        if(cursor==limit){rest.push_back(path);return;}
        int d=int(path.size()), j=-1;
        assert(d<=113 && cursor>=0 && cursor<limit);
        depth=max(d,depth);
        bool divide;
        Box before=b;
        trace*=UINT64_C(1099511628211);
        if(produce || bits[cursor]=='0'){
            Z old=label();
            divide=!s.leaf(b,d,j);
            if(produce)bits.push_back(divide?'1':'0');
            else if(divide){
                cout<<"REJECT open-leaf "<<path<<endl;
                exit(9);
            }
            if(!divide){
                assert(1<=label()-old && label()-old<=5);
                trace+=uint64_t(label()-old);
            }
        }else{
            assert(bits[cursor]=='1');
            divide=true;
        }
        ++cursor;
        if(!divide)return;
        int a=-1;
        Pair c=bisect(before,s.kind,d,a);
        if(produce){
            assert(j==a && b.x[j]==c.first.r[j]);
            assert(b.l==c.first.l && b.r==c.second.r);
        }
        trace+=uint64_t((2+a)*Q+c.first.r[a]);
        path.push_back('0');
        visit(c.first,path);
        path.back()='1';
        visit(c.second,path);
        path.pop_back();
    }
};

int run(int kind){
    checkRounding();
    int err=errorNumerator[kind];
    initrates("C8f.tab",err);
    pattern.init();
    initCoef(kind);
    cout<<"READY "<<DOMAIN38<<' '<<P03_ENGINE<<' '<<P03_FAST<<' '<<kind
        <<' '<<err<<' '<<gb.r<<' '<<maxcoeff<<endl;
    string line;
    while(getline(cin,line)){
        istringstream in(line);
        int id,n;
        string path,bits,tail;
        if(!(in>>id>>path>>n>>bits) || in>>tail || id<0 || id>=31 ||
           n<=0 || n>100000 || path.size()>113)return 2;
        if(path=="-")path.clear();
        bool produce=bits=="-";
        if(!produce && (int(bits.size())!=n || bits.find_first_not_of("01")!=string::npos))
            return 2;
        Task t{{kind},produce?"":bits,n,produce};
        t.visit(at(id,kind,path),path);
        auto& s=t.s;
        Z leaves=s.excluded+s.simple+s.full+s.tight+s.smooth;
        if(t.cursor!=n){cout<<"REJECT extra-bits"<<endl;return 9;}
        assert(n+1==2*leaves+Z(t.rest.size()) && s.nodes==(produce?n:leaves));
        cout<<id<<' '<<(path.empty()?"-":path)<<' '<<n<<' '<<t.depth
            <<' '<<s.excluded<<' '<<s.simple<<' '<<s.full<<' '<<s.tight<<' '<<s.smooth
            <<' '<<t.trace<<' '<<(produce?t.bits:"-");
        for(auto& item:t.rest)cout<<' '<<item;
        cout<<endl;
        if(!cout)return 3;
    }
    return cin.eof()?0:2;
}
}

