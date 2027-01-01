#include "order.h"
#include "dual.h"
#include "loc.h"
#include "eligible.h"
#include "chains.h"
#include "top.h"
#include "search.h"
long long cnt[12]={};
struct Filter:Sectors{
    M G,All,u0;int inactiveSet;
    bool circuit(int i,M f){
        M spoke=0,touched=0,pos=0,neg=0;
        int x=0,y=0;
        for(M z=f;z;z&=z-1){
            M t=tri[low(z)]&inc[i];assert(popcount(t)==2);
            touched|=spoke&t;spoke|=t;
        }
        if(spoke!=touched||popcount(spoke)<3||popcount(spoke)!=popcount(f))return false;
        M part=spoke&-spoke;
        do{
           M a=part;
           for(M z=f;z;z&=z-1){
              M t=tri[low(z)]&inc[i];if(t&part)part|=t;
           }
           if(part==a)break;
        }while(true);
        if(part!=spoke)return false;
        for(M z=spoke;z;z&=z-1){
           int k=low(z);
           x|=1<<((k%2)^(A[k]!=i));y|=1<<(A[k]!=i);
        }
        return x==3&&y==3;
    }
#include "cost.h"
    bool assign(int k,M spoke,M marked,M full){
       if(k==l){
          cnt[3]++;
          for(U z=used;z;z&=z-1){
             M r=privateQ[low(z)]&~marked;
             if(r&(r-1))return true;
          }
          return verify(marked,full,spoke);
       }
       int i=list[k];
       for(auto [s,f,o]:options[i]){
           if((s&spoke&~wall)||(f&full))continue;
           cnt[2]++;
           if((s&~spoke)&&dual(used,All,spoke|s,target,26))continue;
           chosen[i]=f;if(!assign(k+1,spoke|s,marked|f,full|(marked&f)))return false;
       }
       return true;
    }
    bool work(U s,M e,M w,M twice,int star,M all,M g){
       cnt[0]++;
       fill_n(chosen,6,M(0));All=all;G=g;inactiveSet=star;
       wall=w;target=twice;l=0;
       assert(prepare(s,e));
       u0=w|(all&~e);
       int skip=0;for(int i=0;i<6;i++)if(!sizev[i])skip|=1<<i;
       assert(eligible(w,twice,star|skip));
       if(popcount(all)*2+6-popcount(unsigned(star))<40)return true;
       for(int i=0;i<6;i++)if(!(star>>i&1)){
          M f=0;
          for(M z=has[i]&faces&~three;z;z&=z-1)if(!(tri[low(z)]&inc[i]&~cand[i]))f|=z&-z;
          auto &v=options[i];v.clear();
          if(sizev[i])fan(i,f,0,0,0);else v.push_back({0,0,0});
          int r=0;
          for(auto p:v){
             if(p.once!=(w&inc[i]&~group2))continue;
             if(!circuit(i,p.t|(G&has[i])))continue;
             v[r++]=p;
          }
          v.resize(r);
          if(!v.size())return true;
          list[l++]=i;
       }
       sort(list,list+l,[&](int i,int j){return options[i].size()<options[j].size();});
       cnt[1]++;
       return assign(0,u0,multi,three);
    }
};
// One complete record per line. The last field is a diagnostic, not a bound.
struct Candidate {
    string word;
    U S;
    M E, w, t;
    unsigned r;
    M all, g;
};

bool parse(const string& line, Candidate& c) {
    istringstream in(line);
    string tag, token;
    if (!(in >> tag >> c.word) || tag != "test" || c.word.size() != 12)
        return false;
    for (int i = 0; i < 6; ++i) {
        int a = c.word[i]-'0', b = c.word[(i+1)%6]-'0', d = c.word[6+i]-'0';
        if (a < 0 || a > 1 || d < max(a,b) || d > 1+min(a,b)) return false;
    }
    auto mask = [&](auto& value, int width) {
        if (!(in >> token)) return false;
        const char *end = token.data()+token.size();
        auto [ptr, err] = from_chars(token.data(), end, value);
        return err == errc{} && ptr == end && value < (M(1) << width);
    };
    if (!mask(c.S,24) || !mask(c.E,36) || !mask(c.w,36) || !mask(c.t,36)
        || !mask(c.r,6) || !mask(c.all,36) || !mask(c.g,54)) return false;
    double diagnostic;
    if (!(in >> diagnostic) || !isfinite(diagnostic)) return false;
    in >> ws;
    return in.eof() && c.S && !(c.w & c.t) && !((c.w | c.t) & ~c.E)
           && !(c.E & ~c.all);
}

int main() {
    string line, last;
    vector<Candidate> rows;
    while (getline(cin, line)) {
        Candidate c;
        if (cin.eof() || !parse(line, c)) {
            cerr << "malformed row " << rows.size()+1 << endl;
            return 2;
        }
        rows.push_back(c);
    }
    if (cin.bad() || !cin.eof() || ferror(stdin)) {
        cerr << "input read error" << endl;
        return 3;
    }
    if (rows.size() != 49826) {
        cerr << "unexpected selected count " << rows.size() << endl;
        return 4;
    }
    unique_ptr<Filter> p;
    for (const auto& [s,S,E,w,t,r,all,g] : rows) {
        if (cnt[0]%500 == 0)
            cerr << "at " << cnt[0] << " " << s << " " << cnt[2] << " "
                 << cnt[5] << " " << cnt[8] << " " << clock()*1./CLOCKS_PER_SEC << endl;
        if (last != s) { last=s; p=make_unique<Filter>(); p->init(s); }
        M edges = 0;
        for (U z=S; z; z&=z-1) edges |= p->Q[low(z)];
        if (edges != E) {
            cerr << "inconsistent support on row " << cnt[0]+1 << endl;
            return 2;
        }
        if (!p->work(S,E,w,t,r,all,g)) {
            cerr << "unresolved row " << cnt[0] << " " << s << endl;
            return 1;
        }
    }
    for (auto x:cnt) cerr << x << " ";
    cerr << clock()*1./CLOCKS_PER_SEC << endl;
    if (cnt[0] != rows.size()) return 4;
    cout << "consumed " << cnt[0] << " comparisons " << cnt[8] << endl;
    return cout ? 0 : 5;
}
