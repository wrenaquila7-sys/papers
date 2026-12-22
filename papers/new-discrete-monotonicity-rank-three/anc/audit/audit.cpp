// audit.cpp : the second program for the search of Section 6 of the paper (Appendix A.3).
// It reads the list written by audit_inputs.py: the types of placements for 5, 6, 7, 8 positions, the 168 linear
// bijections of F_2^3, and then sets O that contain eight or nine points of a marked plane, each with the affine
// bijections that preserve it and the marked plane.
// Build:  g++ -std=c++17 -O3 audit.cpp -o audit      (keep assertions enabled)
// Usage:  python3 audit_inputs.py > audit.dat && ./audit < audit.dat      (optional arguments: lo hi, default 14 23)
// It first runs the control of Appendix A.5 (the set with mask 1867775 and the target 36 must give a surviving
// prefix), then prints the number of sets examined for each k. It prints "prefix survived" and exits with status 1
// if a set O has an alive complete node.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using I = unsigned int;
using A = array<I,8>;
using L = array<int,8>;
using Perm = array<int,27>;
using Slots = array<A,8>;
const I FULL=(1<<27)-1;
I one(int i){return I(1)<<i;}
int pop(I x){return __builtin_popcount(x);}
int take(I& x){int t=__builtin_ctz(x); x^=one(t);return t;}
vector<L> pos[9],GL;
vector<Perm> aut;
I occ,neighbor[27],revmap[27][3][512];
int third[27][27],r0,r1;
long long arrived[9];
int tr(int a,int b){ // third point completing a line, calculated digit by digit
    int s=0;
    for(int q:{1,3,9})s+=q*((6-(a/q)%3-(b/q)%3)%3);
    return s;
}
I mirror(int x,I u){
    auto& t=revmap[x];return t[0][u%512]|t[1][(u/512)%512]|t[2][u>>18];
}
struct Plane {I pl; I acceptable;};
vector<Plane> planes;
I triple(I u){
    I res=0;
    for(I a=u;a;){
        int i=take(a);
        for(I b=a;b;){
            int j=take(b);
            for(I c=b;c;){
                int k=take(c);
                res|=one(third[third[i][j]][third[0][k]]);
            }
        }
    }
    return res&~1u;
}
void prepare(){
    for(int x=0;x<27;x++)neighbor[x]=mirror(x,occ)&occ;
    int k=pop(occ);
    r0=k<19?4:(k<22?5:6);
    r1=(64*k)/27+1-8*r0;
    planes.clear();
    for(int i=1;i<27;i++)if(i>third[0][i]){
        I P[3]={};
        for(int j=0;j<27;j++){
            int d=0;
            for(int c:{1,3,9}) d+=(i/c%3)*(j/c%3);
            P[d%3]|=one(j);
        }
        for(int c=0;c<3;c++){
            I f=triple(P[(c+1)%3]&occ)&mirror(0,triple(P[(c+2)%3]&occ));
            planes.push_back({P[c],f|mirror(0,f)});
        }
    }
    assert(planes.size()==39);
}

struct Row {
    I labels;   // chosen labels
    L type;     // label at a position
    A need;     // midpoint masks
    A upper;    // tightened by the single-row test
    int gain;
    int ln;     // number of full lines
    I dir;      // possible line directions
    bool planeOK(I total) const {
        for(auto p:planes) if(!(total&~p.pl)) {
            // A planar row of size six exists when k=23, so its rejection needs k<=22.
            assert(pop(occ)<=22 || pop(labels)!=6);
            return pop(labels)==5 && ln==1 && (p.acceptable&dir);
        }
        return true;
    }
    bool init(){
        need.fill(0);upper.fill(occ);
        need[0]=labels;
        gain=pop(labels)-r0;
        ln=0;dir=0;
        // Work through unordered pairs and account for their third points.
        for(int j=0;j<8;j++)if(type[j]!=-1)
            for(int i=0;i<j;i++){
                int x=type[i],y=type[j],z=third[x][y];
                need[i^j]|=one(z);
                for(int k=j+1;k<8;k++)if(type[k]==z){
                    if(type[k^i^j]<0)return false;
                    ++ln;
                    dir|=one(third[x][third[0][y]]);
                }
            }
        for(int d=0;d<8;d++){
            I F=need[d];
            while(F) upper[d]&=neighbor[take(F)];
            if(need[d]&~upper[d])return false;
        }
        return planeOK(upper[0]);
    }
    Row permute(const L& g) const {
        Row r=*this;
        for(int i=0;i<8;i++){
            r.type[g[i]]=type[i];r.upper[g[i]]=upper[i];r.need[g[i]]=need[i];
        }
        return r;
    }
    vector<I> code(const Perm& g) const {
        vector<I> v;
        for(int i=0;i<8;i++) if(type[i]>=0)
        for(int j=0;j<i;j++) if(type[j]>=0)
        for(int k=0;k<j;k++) if(type[k]>=0) {
            int m=i^j^k;
            if(m<k && type[m]>=0)
                v.push_back(one(g[type[i]])|one(g[type[j]])|one(g[type[k]])|one(g[type[m]]));
        }
        sort(v.begin(),v.end());
        return v;
    }
    bool lead() const {
        Perm id; iota(id.begin(),id.end(),0);
        auto cmp=code(id);
        for(auto &g:aut) {
            I image=0;
            for(int t:type)if(t!=-1) image|=one(g[t]);
            if(image>labels || (image==labels && code(g)>cmp))return false;
        }
        return true;
    }
};
using Set = array<const Row*,8>;
bool validate(const Set& rows,A& dom){
    // Recompute simultaneous restrictions without using a parent state.
    dom.fill(occ);
    A req{};
    for(int p=0;p<8;p++)if(auto r=rows[p])
        for(int d=0;d<8;d++){
            dom[p^d]&=r->upper[d];req[p^d]|=r->need[d];
        }
    Slots Y{};
    A old;
    do {
        old=dom;
        I unplaced=occ;
        for(auto a:rows)if(a)unplaced&=~a->labels;
        for(int q=0;q<8;q++)if(!rows[q]){
            I special=unplaced;
            for(int j=0;j<8;j++)if(j!=q && !rows[j])special&=~dom[j];
            req[q]|=special;
            while(special)dom[q]&=neighbor[take(special)];
        }
        for(int p=0;p<8;p++){
            if(req[p]&~dom[p])return false;
            auto r=rows[p];
            if(!r) {unplaced&=~dom[p];continue;}
            I actual=0;
            for(int i=0;i<8;i++)if(r->type[i]!=-1){
                I can=dom[p];
                for(int d=1;d<8;d++){
                    int y=r->type[i^d];
                    if(y!=-1)can&=mirror(y,dom[p^d]);
                }
                if(!(can&one(r->type[i])))return false;
                actual|=Y[p][i]=can;
            }
            if(req[p]&~actual || !r->planeOK(actual))return false;
            dom[p]=actual;
            if(actual==r->labels)
                for(int i=0;i<8;i++)if(r->type[i]!=-1)Y[p][i]=one(r->type[i]);
        }
        if(unplaced)return false;
    }while(old!=dom);
    for(int p=0;p<8;p++)if(auto a=rows[p])
    for(int q=0;q<p;q++)if(auto b=rows[q]){
        I common=a->labels&b->labels;
        while(common){
            int x=take(common);
            int i=find(a->type.begin(),a->type.end(),x)-a->type.begin();
            int j=find(b->type.begin(),b->type.end(),x)-b->type.begin();
            I left=Y[p][i^p^q]^0u;
            I right=Y[q][j^p^q];
            if(!(mirror(x,left)&right&~one(x)))return false;
        }
    }
    return true;
}

vector<Row> reps;
void listRows(){
    vector<I> good{0};
    // Build all eligible cliques by adding one vertex of the graph at a time.
    for(I rem=occ;rem;){
        int j=take(rem);
        for(int i=int(good.size())-1;i>=0;i--)
            if(!(good[i]&~neighbor[j]) && pop(good[i])<8)good.push_back(good[i]|one(j));
    }
    reps.clear();
    Set blank{};
    for(I c:good)if(pop(c)>r0)for(auto& p:pos[pop(c)]){
        Row r;r.labels=c;r.type.fill(-1);
        int i=0;
        for(I rem=c;rem;)r.type[p[i++]]=take(rem);
        if(!r.init())continue;
        blank[0]=&r;
        A temp;
        if(!validate(blank,temp))continue;
        r.upper=temp;
        reps.push_back(r);
    }
}
using Lists = array<vector<const Row*>,8>;
bool fits(const Row& b,int p,const A& dom){
    if(b.labels&~dom[p])return false;
    for(int i=1;i<=7;i++)if(b.need[i]&~dom[p^i])return false;
    return true;
}
bool choose(Set& rows,const Lists& lists,int todo,int amount,int depth){
    if(amount<=0)return true;
    int avail=0,p=-1;
    for(int t=1;t<8;t++)if((todo>>t&1) && !lists[t].empty()){
        avail+=lists[t].front()->gain;
        if(p<0 || lists[t].size()<lists[p].size())p=t;
    }
    if(avail<amount)return false;
    int rest=todo^one(p);
    for(auto a:lists[p]){
        if(avail-lists[p].front()->gain+a->gain<amount)break;
        rows[p]=a;
        A bound;
        if(validate(rows,bound)){
            ++arrived[depth];
            if(a->gain>=amount)return true;
            Lists cut;
            for(int i=1;i<8;i++)if(rest>>i&1)
                for(auto b:lists[i])if(fits(*b,i,bound))cut[i].push_back(b);
            if(choose(rows,cut,rest,amount-a->gain,depth+1))return true;
        }
        rows[p]=nullptr;
    }
    return choose(rows,lists,rest,amount,depth);
}
bool test(int control=0){
    prepare();
    if(control)r1=control-8*r0;
    listRows();
    sort(reps.begin(),reps.end(),[](const Row& a,const Row& b){return a.gain>b.gain;});
    if(reps.empty() || reps[0].gain*8<r1)return false;
    vector<Row> ext;
    ext.reserve(168*reps.size());
    for(auto& a:reps)for(auto& g:GL)ext.push_back(a.permute(g));
    Set rows{};
    for(auto& first:reps){
        if(first.gain*8<r1 || !first.lead())continue;
        rows[0]=&first;
        ++arrived[1];
        if(first.gain>=r1)return true;
        Lists Q;
        for(int p=1;p<8;p++)for(size_t i=0;i<ext.size();i+=168){
            if(ext[i].gain>first.gain || (ext[i].labels&~first.upper[p])) continue;
            for(int j=0;j<168;j++)if(fits(ext[i+j],p,first.upper))Q[p].push_back(&ext[i+j]);
        }
        if(choose(rows,Q,254,r1-first.gain,2))return true;
    }
    return false;
}
int main(int argc,char**argv){
    for(int i=0;i<27;i++)for(int j=0;j<27;j++){
        third[i][j]=tr(i,j);
        for(int b=0;b<512;b++)if(b&one(j%9))revmap[i][j/9][b]|=one(third[i][j]);
    }
    for(int h=5;h<=9;h++){
        int n;cin>>n;
        auto& list=h==9?GL:pos[h];
        list.resize(n);
        for(auto& a:list)for(int j=0;j<min(8,h);j++)cin>>a[j];
    }
    assert(GL.size()==168);
    occ=1867775;
    assert(test(36));
    cout<<"lowered-cap control survived"<<endl;
    int buckets[28]={};
    int lo=argc>=2?stoi(argv[1]):14,hi=argc>=3?stoi(argv[2]):23;
    int m;
    fill(begin(arrived),end(arrived),0);
    while(cin>>occ>>m){
        aut.resize(m);
        for(auto& a:aut)for(int& x:a)cin>>x;
        int k=pop(occ);
        if(k<lo || k>hi)continue;
        ++buckets[k];
        if(test()){
            cout<<"prefix survived "<<occ<<" k="<<k<<endl;
            return 1;
        }
        if(buckets[k]==1)cout<<"started k "<<k<<endl;
    }
    for(int k=lo;k<=hi;k++)cout<<"k "<<k<<" checked "<<buckets[k]<<endl;
    cout<<"admissible";
    for(auto t:arrived)cout<<" "<<t;
    cout<<endl;
}
