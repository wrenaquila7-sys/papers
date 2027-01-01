// New traversal for the directed predicates in Lan Light, v1.0.1.
// Uses the original forest's splitting hints. See SOURCES.md and MIT.txt.
#include <zlib.h>
#include <cstring>
#include <ctime>
#include "split.hpp"
using namespace Proof37;
using Proof37::Forest::bisect;
constexpr int last=30;
int mode,kind,portion,parts,kind0,id,eps,skip,depth0,probelimit,nmax;
unsigned char *buff;
int pos,nbits;
int64_t leaves,assigned,examined,pruned,rejected,nodes,tried,refines;
int level,deepest;
int64_t cap;
Search replay_search;
void boxout(const char* msg,const Box&x,int d){
    printf("%s %d %d %lld",msg,id,d,(long long)leaves);
    for(int i=0;i<6;i++)printf(" %lld %lld",(long long)x.l[i],(long long)x.r[i]);
    putchar('\n');fflush(stdout);
}
// Trial searches can report budget failures. Certified runs demand zero failures.
bool verify(Box x,int d){
    if(cap<=0)return false;
    --cap;
    int axis=-1;++tried;
    if(replay_search.leaf(x,d,axis))return true;
    if(axis<0||cap<=0)return false;
    assert(d<=112&&axis<6);
    assert(x.l[axis]<x.x[axis]&&x.x[axis]<x.r[axis]);
    Box a=x,b=x;
    a.r[axis]=b.l[axis]=x.x[axis];
    ++refines;
    return verify(a,d+1)&&verify(b,d+1);
}
// Group some sibling leaves.
// Recompute the ends from the prefix code. A successful probe verifies
// the whole original box using the new price table and current mode.
std::vector<int> after;
int buildIndex(int t,int d){
    assert(t<nbits&&d<=113);
    int z=t+1;
    if(buff[t/8]>>(t%8)&1){
        z=buildIndex(z,d+1);
        z=buildIndex(z,d+1);
    }
    assert((z-t)%2==1);
    return after[t]=z;
}
int64_t saved,retries;
bool restrictZone(Box&x){
    if(id!=30)return true;
    if(!mode)x.r[2]=min(x.r[2],Q);
    else for(int i=2;i<6;i++)x.l[i]=max(x.l[i],Q);
    for(int i=0;i<6;i++)if(x.l[i]>=x.r[i])return false;
    return true;
}
void visit(Box x,int d,int parent=50000001){
    assert(pos<nbits&&d<=113);
    int cur=pos,stop=after[pos];
    int64_t m=(stop-pos+1)/2;
    int64_t lo=portion*(int64_t(nbits)+1)/2/parts,hi=(portion+1)*(int64_t(nbits)+1)/2/parts;
    if(leaves>=hi||leaves+m<=lo){
        pos=stop;leaves+=m;
        return;
    }
    int one=1,two=1;
    if(id==9||id==10||id==11||id==21){one=64;two=8;}
    if(id==30){one=512;two=16;}
    if(m>1&&leaves>=lo&&leaves+m<=hi&&skip==1&&!depth0&&
       ((m<=one&&one<parent)||(m<=two&&two<parent))){
        Box q=x;int axis=-1;
        if(!restrictZone(q)){
            assigned+=m;pruned+=m;leaves+=m;pos=stop;
            return;
        }
        ++tried;
        if(replay_search.leaf(q,d,axis)){
            assigned+=m;examined+=m;leaves+=m;pos=stop;saved+=m-1;
            return;
        }
        ++retries;
    }
    ++pos;
    if(buff[cur/8]>>(cur%8)&1){
        int j=-1;
        auto [a,b]=bisect(x,kind,d,j);
        visit(a,d+1,m);visit(b,d+1,m);
        assert(pos==stop);
        return;
    }
    assert(m==1&&lo<=leaves&&leaves<hi);
    deepest=max(deepest,d);
    int64_t idx=leaves++;
    ++assigned;
    if(d<depth0||(skip>1&&idx%skip))return;
    if(!restrictZone(x)){++pruned;return;}
    ++examined;
    cap=probelimit;
    if(!verify(x,d)){
       if(rejected<nmax)boxout("OPEN",x,d);
       ++rejected;
    }
}
#ifdef RETRY
// Standalone proof of boxes duplicated verbatim from OPEN records.
int main(int argc,char**argv){
    assert(argc==6);
    mode=atoi(argv[1]);eps=atoi(argv[2]);kind=atoi(argv[4]);probelimit=atoi(argv[5]);
    assert(0<=kind&&kind<=3&&0<=mode&&mode<=2&&(!mode||kind==3));
    assert(0<eps&&eps<=30000&&probelimit>0);
    checkRounding();
    markedMode=mode;
    initrates(argv[3],eps);Project::load(argv[3]);
    pattern.init();initCoef(kind);
    printf("AGAIN mode %d kind %d error %d engine %d budget %d\n",mode,kind,eps,P03_ENGINE,probelimit);
    string tag;
    replay_search=Search{kind};
    while(cin>>tag){
        assert(tag=="OPEN");
        int d;
        assert(cin>>id>>d>>leaves);
        assert(0<=id&&id<=30&&0<=d&&d<=113&&leaves>0&&(!mode||id==30));
        assert(kind==(id<17?0:id<26?1:id==26?2:3));
        assert(P03_ENGINE==(id<17?3:id==20||id==21?2:1));
        Box x{};
        for(int i=0;i<6;i++){
            assert(cin>>x.l[i]>>x.r[i]);
            assert(Q/1024<=x.l[i]&&x.l[i]<x.r[i]&&x.r[i]<=3*Q/2);
        }
        ++examined;cap=probelimit;
        bool ok=verify(x,d);
        boxout(ok?"CLOSED":"OPEN",x,d);
        if(!ok)++rejected;
    }
    assert(cin.eof()&&tried==replay_search.nodes&&examined>0);
    if(!rejected)assert(tried==examined+2*refines);
    printf("END boxes %ld calls %ld failed %ld height %d CPU %.2f\n",long(examined),long(tried),long(rejected),replay_search.depth,double(clock())/CLOCKS_PER_SEC);
}
#else
int main(int argc,char**argv){
    assert(argc==13);
    mode=atoi(argv[1]);eps=atoi(argv[2]);
    int from=atoi(argv[5]),to=atoi(argv[6]);portion=atoi(argv[7]);parts=atoi(argv[8]);
    depth0=atoi(argv[9]);skip=atoi(argv[10]);probelimit=atoi(argv[11]);nmax=atoi(argv[12]);
    assert(0<=from&&from<=to&&to<=30&&portion>=0&&portion<parts&&parts<=5000&&depth0>=0&&skip>0);
    kind=from<=16?0:from<=25?1:from==26?2:3;
    assert(mode>=0&&mode<=2&&(!mode||from==30)&&eps>0&&eps<30000);
    checkRounding();
    markedMode=mode;
    initrates(argv[3],eps); Project::load(argv[3]);
    pattern.init();initCoef(kind);
    printf("RUN mode %d kind %d error %d engine %d route %d %d portion %d %d depth %d stride %d budget %d\n",mode,kind,eps,P03_ENGINE,from,to,portion,parts,depth0,skip,probelimit);
    gzFile f=gzopen(argv[4],"rb");assert(f);
    char h[10];assert(gzread(f,h,10)==10);
    for(id=0;id<=to;id++){
        nbits=0;assert(gzread(f,&nbits,4)==4);assert(nbits>0&&nbits%2==1&&nbits<50000000);
        int bytes=(nbits+7)/8;
        buff=new unsigned char[bytes];
        assert(gzread(f,buff,bytes)==bytes);
        if(id>=from){
            replay_search=Search{kind};
            leaves=assigned=examined=rejected=pruned=refines=tried=pos=deepest=0;
            saved=retries=0;
            after.resize(nbits);
            assert(buildIndex(0,0)==nbits);
            visit(rootBox(id,kind),0);
            assert(pos==nbits&&leaves==(nbits+1)/2);
            assert(assigned==(portion+1)*leaves/parts-portion*leaves/parts);
            assert(depth0>0||skip>1||assigned==pruned+examined);
            assert(tried==replay_search.nodes);
            if(!rejected)assert(tried==examined-saved+2*refines+retries);
            printf("PACK %02d saved %ld retries %ld\n",id,long(saved),long(retries));
            printf("DONE %02d total %ld selected %ld pruned %ld checked %ld calls %ld failed %ld height %d CPU %.2f\n",
                    id,long(leaves),long(assigned),long(pruned),long(examined),long(tried),long(rejected),replay_search.depth,double(clock())/CLOCKS_PER_SEC);
            fflush(stdout);
        }
        delete[]buff;
    }
    gzclose(f);
}
#endif
