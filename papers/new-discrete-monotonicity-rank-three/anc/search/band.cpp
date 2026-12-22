// band.cpp : the search over parity rows of Section 6 of the paper (Theorem 6.6), for 14 <= k <= 23.
// Build:  g++ -std=c++17 -O3 band.cpp -o band        (keep assertions enabled)
// Usage:  ./band             k = 15, ..., 23
//         ./band lo hi       lo <= k <= hi, where 14 <= lo <= hi <= 23
//         ./band lo hi s     the same, visiting the k-subsets in another order (0 <= s < 27)
//         ./band control T   the set O of the first control of Appendix A.5 (mask 1867775) with the target T
// For each k the program prints the number of k-subsets of F_3^3, the number of orbits, floor(64k/27) and the numbers
// of alive nodes of length 1, 2, ... It prints "surviving prefix" and exits with status 1 if it finds an alive
// complete node. Labels are numbered x + 3y + 9z, parities and positions by their binary digits, subsets are bit sets.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Mask=uint32_t;
using Count=uint64_t;
constexpr Mask universe=(1u<<27)-1;
inline Mask bit(int x) { return 1u<<x; }
inline int sizeOf(Mask s) { return __builtin_popcount(s); }
inline int firstBit(Mask s) { return __builtin_ctz(s); }
#define EACH(x,S) for (Mask left_##x=(S), x; left_##x && (x=firstBit(left_##x),true); left_##x&=left_##x-1)
using Labels=array<Mask,8>;
using BinaryMap=array<int,8>;
using Map=array<int,27>;

// Coordinates in F3^3 are encoded by ternary digits, in F2^3 by binary digits.
int plus3[27][27],opposite[27],middle[27][27];
Mask planes[39],lines3[117],shiftTable[27][3][512];
vector<BinaryMap> binary;
vector<Map> linear;
int K, baseline, goal;
Mask O,adj[27];
vector<Map> stabilizer;
inline int add(int a,int b) { return plus3[a][b]; }
inline Mask reflect(int x,Mask s) { // -x-s
    return shiftTable[x][0][s&511]|shiftTable[x][1][s>>9&511]|shiftTable[x][2][s>>18];
}
Mask common(Mask s) {
    Mask a=O;
    EACH(i,s) a&=adj[i];
    return a;
}
void init() {
    for(int i=0;i<27;i++) {
        for(int j=0;j<27;j++) plus3[i][j]=(i%3+j%3)%3+3*((i/3%3+j/3%3)%3)+9*((i/9+j/9)%3);
        opposite[i]=add(i,i);
    }
    int f=0,l=0;
    for(int i=0;i<27;i++) {
        for(int j=0;j<27;j++) middle[i][j]=opposite[add(i,j)];
        for(int j=0;j<3;j++) for(int s=0;s<512;s++)
            EACH(t,s) shiftTable[i][j][s]|=bit(middle[i][t+9*j]);
        if(i>=opposite[i]) continue;
        for(int j=0;j<27;j++) {
            int dot=(i%3*(j%3)+i/3%3*(j/3%3)+i/9*(j/9))%3;
            planes[f+dot]|=bit(j);
            int a=add(i,j),b=add(opposite[i],j);
            if(j<min(a,b)) lines3[l++]=bit(j)|bit(a)|bit(b);
        }
        f+=3;
    }
    assert(f==39 && l==117);
    for(int i=1;i<8;i++) for(int j=1;j<8;j++) for(int t=1;t<8;t++)
        if(i!=j && i!=t && j!=t && (i^j)!=t)
            binary.push_back({0,i,j,i^j,t,t^i,t^j,t^i^j});
    for(int i=1;i<27;i++) for(int j=1;j<27;j++) if(j!=i && j!=opposite[i]) {
        Map g{};
        Mask span=0;
        int a[3]={0,i,opposite[i]},b[3]={0,j,opposite[j]};
        for(int x=0;x<9;x++) {
            g[x]=add(a[x%3],b[x/3]);
            span|=bit(g[x]);
        }
        EACH(c,universe^span) {
            for(int x=0;x<18;x++) g[x+9]=add(g[x],c);
            linear.push_back(g);
        }
    }
    assert(binary.size()==168 && linear.size()==11232);
}
void setup(Mask o) {
    O=o;
    K=sizeOf(O);
    baseline=(K<=18?4:K<=21?5:6);
    goal=64*K/27+1;
    for(int i=0;i<27;i++) adj[i]=O&reflect(i,O);
    // All affine symmetries of O. The image of one missed label determines the translation.
    stabilizer.clear();
    Mask holes=universe^O;
    int u=firstBit(holes);
    for(const Map& g:linear) EACH(y,holes) {
        int t=add(y,opposite[g[u]]);
        bool ok=true;
        EACH(x,holes) if(O&bit(add(g[x],t))) { ok=false; break; }
        if(ok) {
            Map a;
            for(int i=0;i<27;i++) a[i]=add(g[i],t);
            stabilizer.push_back(a);
        }
    }
    assert(!stabilizer.empty());
}
bool planar(Mask s) {
    for(Mask p:planes) if(!(s&~p)) return true;
    return false;
}
Mask sums(Mask s) {
    Mask result=0;
    EACH(i,s) EACH(j,s & (bit(i)-1)) EACH(l,s & (bit(j)-1))
        result|=bit(add(add(i,j),l));
    return result&~1u;
}
// The plane test (Definition 6.1): may the full set of labels of a row of size h lie inside allowed?
bool shape(int h,Mask chosen,Mask allowed) {
    if(!planar(allowed)) return true;
    if(h>=6) {
        // A planar row of size six exists when K=23, so this rejection needs K<=22 or h>=7.
        assert(K<=22 || h>=7);
        return false;
    }
    Mask direction=0;
    for(Mask l:lines3) if(!(l&~chosen)) {
        if(direction) return false;
        int a=firstBit(l),b=firstBit(l^bit(a));
        direction=bit(add(a,opposite[b]))|bit(add(b,opposite[a]));
    }
    if(!direction) return false;
    for(int i=0;i<39;i++) if(!(allowed&~planes[i])) {
        int j=i-i%3;
        Mask u=sums(O&planes[j+(i+1)%3]),v=sums(O&planes[j+(i+2)%3]);
        return direction&u&reflect(0,v);
    }
    return false;
}

struct Row {
    int h;
    array<int,8> label;     // -1 at empty positions
    Labels forced,possible; // indexed by parity difference from this row
    Row moveBy(const BinaryMap& g) const {
        Row r;
        r.h=h;
        for(int i=0;i<8;i++) {
            r.label[g[i]]=label[i];
            r.forced[g[i]]=forced[i];
            r.possible[g[i]]=possible[i];
        }
        return r;
    }
};
vector<Row> norm[9];
vector<array<Row,168>> copies[9];
void finish(Row& r) {
    r.forced.fill(0);
    for(int i=0;i<8;i++) if(r.label[i]>=0) {
        for(int j=0;j<=i;j++) if(r.label[j]>=0) {
            int z=middle[r.label[i]][r.label[j]];
            r.forced[i^j]|=bit(z);
            // A collinear triple has an integral centroid in its xor position.
            for(int l=0;l<j;l++) if(r.label[l]==z && r.label[i^j^l]<0) return;
        }
    }
    Mask cover=0;
    for(int i=0;i<8;i++) {
        r.possible[i]=common(r.forced[i]);
        if(r.forced[i]&~r.possible[i]) return;
        cover|=r.possible[i];
    }
    if(cover!=O || !shape(r.h,r.forced[0],r.possible[0])) return;
    norm[r.h].push_back(r);
}
// First three labels have positions 0,1,2. First position outside their plane is 4.
void arrange(Row& r,Mask todo,Mask used) {
    if(!todo) {finish(r);return;}
    int x=firstBit(todo);
    Mask options=255^used;
    if(!(used&240)) options&=bit(3)|bit(4);
    EACH(i,options) {
        r.label[i]=x;
        arrange(r,todo^bit(x),used|bit(i));
        r.label[i]=-1;
    }
}
void cliques(Mask S,Mask more) {
    int h=sizeOf(S);
    if(h>baseline) {
        Row r;
        r.h=h;
        r.label.fill(-1);
        Mask todo=S;
        for(int i=0;i<3;i++) {
            r.label[i]=firstBit(todo);
            todo&=todo-1;
        }
        arrange(r,todo,7);
    }
    if(h==8) return;
    while(h+sizeOf(more)>baseline && more) {
        int x=firstBit(more);
        more&=more-1;
        cliques(S|bit(x),more&adj[x]);
    }
}
// Among first rows related by the affine stabilizer of O, use only the least.
// Compare label masks, then positions in increasing label order after normalization.
bool canonical(const Row& a) {
    Mask S=a.forced[0];
    for(const Map& g:stabilizer) {
        Mask C=0;
        EACH(x,S) C|=bit(g[x]);
        if(C<S) return false;
        if(C>S) continue;
        int idx[27]={};
        for(int i=0;i<8;i++) if(a.label[i]>=0) idx[g[a.label[i]]]=i;
        int off=-1,u=-1,v=-1,w=-1;
        EACH(x,C) {
            if(off<0) off=idx[x];
            else if(u<0) u=idx[x]^off;
            else if(v<0) v=idx[x]^off;
            else if((idx[x]^off)!=(u^v)) {w=idx[x]^off;break;}
        }
        assert(w>0);
        int code[]={0,u,v,u^v,w,u^w,v^w,u^v^w},newpos[8];
        for(int i=0;i<8;i++) newpos[code[i]^off]=i;
        EACH(x,C) {
            int j=0;
            while(a.label[j]!=int(x)) j++;
            if(newpos[idx[x]]<j) return false;
            if(newpos[idx[x]]>j) break;
        }
    }
    return true;
}

struct State {
    Labels required{},allowed{};
    array<Labels,8> slots{};
    array<const Row*,8> row{};
    State() {allowed.fill(O);}
    bool compatible(int p,const Row& r) const {
        for(int i=0;i<8;i++) if(r.forced[i^p]&~allowed[i]) return false;
        return true;
    }
    bool insert(int p,const Row& r) {
        if(!compatible(p,r)) return false;
        row[p]=&r;
        for(int i=0;i<8;i++) {
            required[i]|=r.forced[i^p];
            allowed[i]&=r.possible[i^p];
            slots[p][i]=r.label[i]<0?0:O;
        }
        bool again=true;
        while(again) {
            again=false;
            for(int q=0;q<8;q++) if(const Row* a=row[q]) {
                Mask all=0;
                for(int i=0;i<8;i++) if(a->label[i]>=0) {
                    Mask t=slots[q][i]&allowed[q];
                    for(int j=0;j<8;j++) if(a->label[j]>=0)
                        t&=reflect(a->label[j],allowed[q^i^j]);
                    if(!(t&bit(a->label[i]))) return false;
                    if(t!=slots[q][i]) {slots[q][i]=t;again=true;}
                    all|=t;
                }
                if(required[q]&~all) return false;
                if(!shape(a->h,a->forced[0],all)) return false;
                if(sizeOf(all)==a->h) { // equality N2=N3 in the divided fibre
                    for(int i=0;i<8;i++) if(sizeOf(slots[q][i])>1) {
                        slots[q][i]=bit(a->label[i]);again=true;
                    }
                }
                if(allowed[q]!=all) {allowed[q]=all;again=true;}
            }
            Mask cover=0,twice=0;
            for(int q=0;q<8;q++) {
                Mask c=row[q]?row[q]->forced[0]:allowed[q];
                twice|=cover&c;cover|=c;
            }
            if(cover!=O) return false;
            for(int q=0;q<8;q++) if(!row[q]) {
                Mask unique=allowed[q]&~twice;
                if(unique&~required[q]) {
                    required[q]|=unique;allowed[q]&=common(unique);
                    if(required[q]&~allowed[q]) return false;
                    again=true;
                }
            }
        }
        // Two representatives with the same label force two intermediate points.
        for(int a=0;a<8;a++) if(row[a]) for(int b=0;b<a;b++) if(row[b]) {
            int d=a^b;
            for(int i=0;i<8;i++) if(row[a]->label[i]>=0) {
                int t=row[a]->label[i];
                for(int j=0;j<8;j++) if(row[b]->label[j]==t) {
                    if(!(slots[a][i^d]&~bit(t)&reflect(t,slots[b][j^d]))) return false;
                }
            }
        }
        return true;
    }
};

struct Option {int p;const Row* r;};
Count reached[9];
bool dfs(const State& s,const vector<Option>& v,int need,int depth) {
    if(need<=0) return true;
    int top[8]={},sum=0;
    for(auto a:v) top[a.p]=max(top[a.p],a.r->h-baseline);
    for(int t:top) sum+=t;
    int from=0;
    for(auto [p,u]:v) {
        while(from<p) sum-=top[from++];
        if(sum<need) return false;
        State t=s;
        if(!t.insert(p,*u)) continue;
        reached[depth+1]++;
        int left=need-(u->h-baseline);
        vector<Option> w;
        if(left>0) for(auto a:v) if(a.p>p && t.compatible(a.p,*a.r)) w.push_back(a);
        if(dfs(t,w,left,depth+1)) return true;
    }
    return false;
}
bool solve(Mask o,int target=0) {
    setup(o);
    if(target) goal=target;
    for(int h=0;h<=8;h++) {norm[h].clear();copies[h].clear();}
    cliques(0,O);
    int high=8;
    while(high>baseline && norm[high].empty()) high--;
    if(high*8<goal) return false;
    for(int h=baseline+1;h<=high;h++) {
        copies[h].resize(norm[h].size());
        for(size_t i=0;i<norm[h].size();i++)
            for(int j=0;j<168;j++) copies[h][i][j]=norm[h][i].moveBy(binary[j]);
    }
    for(int h=high;h>baseline && 8*h>=goal;h--) for(const Row& a:norm[h]) {
        if(!canonical(a)) continue;
        State s;
        if(!s.insert(0,a)) continue;
        reached[1]++;
        int need=goal-8*baseline-(h-baseline);
        vector<Option> v;
        if(need>0) for(int p=1;p<8;p++) for(int j=h;j>baseline;j--)
            for(const auto& block:copies[j]) if(!(block[0].forced[0]&~s.allowed[p]))
                for(const Row& b:block) if(s.compatible(p,b)) v.push_back({p,&b});
        if(dfs(s,v,need,1)) return true;
    }
    return false;
}

// Orbits by graph traversal. The generators need only be invertible affine maps.
// Even a proper subgroup is sufficient since the outer loop covers all masks.
struct Action {
    Mask apply[3][512]{};
    Mask operator()(Mask o) const {
        return apply[0][o&511]|apply[1][o>>9&511]|apply[2][o>>18];
    }
};
Action generators[5];
void actions() {
    for(int i=0;i<27;i++) {
        int x=i%3,y=i/3%3,z=i/9;
        int dst[]={add(i,1),y+3*z+9*x,y+3*x+9*z,(x+y)%3+3*y+9*z,(3-x)%3+3*y+9*z};
        for(int t=0;t<5;t++) for(int s=0;s<512;s++) if(s&bit(i%9))
            generators[t].apply[i/9][s]|=bit(dst[t]);
    }
    for(auto& g:generators) assert(g(universe)==universe);
}
void run(int k,Mask seed) {
    fill(reached,reached+9,0);
    vector<bool> seen(1u<<27);
    vector<Mask> q;
    Count sets=0,orbits=0,expected=1;
    for(int i=1;i<=k;i++) expected=expected*(28-i)/i;
    // Gosper enumeration of all masks with k bits, optionally rotate label numbers.
    for(Mask c=bit(k)-1;c<=universe;) {
        Mask o=((c<<seed)&universe)|(c>>(27-seed));
        Mask low=c&(-c),up=c+low;
        c=up|(((c^up)>>2)/low);
        if(seen[o]) continue;
        q.clear();q.push_back(o);seen[o]=true;
        for(size_t i=0;i<q.size();i++) for(const Action& g:generators) {
            Mask t=g(q[i]);
            if(!seen[t]) {seen[t]=true;q.push_back(t);}
        }
        sets+=q.size();orbits++;
        if(solve(o)) {
            cout<<"surviving prefix "<<k<<" "<<o<<endl;
            exit(1);
        }
        assert(q.size()*stabilizer.size()==303264);
    }
    assert(sets==expected);
    cout<<"k "<<k<<" masks "<<sets<<" orbits "<<orbits<<" cap "<<64*k/27<<" prefixes";
    for(int i=1;i<=8;i++) cout<<" "<<reached[i];
    cout<<endl;
}
int main(int argc,char**argv) {
    init();actions();
    if(argc==3 && string(argv[1])=="control") {
        int target=stoi(argv[2]);
        bool yes=solve(1867775,target);
        cout<<"prism mask 1867775 target "<<target<<" survives "<<yes<<endl;
        return !yes;
    }
    int lo=argc>=2?stoi(argv[1]):15,hi=argc>=3?stoi(argv[2]):23;
    int seed=argc>=4?stoi(argv[3]):0;
    assert(14<=lo && lo<=hi && hi<=23 && 0<=seed && seed<27);
    for(int k=lo;k<=hi;k++) run(k,seed);
}
