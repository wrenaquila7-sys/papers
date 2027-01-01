// Geometry of the clipped ordered chamber. Vertices are primitive integer rays.
// All cells visited by cutting are full-dimensional in sum x_i=1.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <numeric>
#include <vector>
#include <map>
#include <string>
#include <utility>
#include <limits>
#ifdef NDEBUG
#error Keep all assertions enabled
#endif
using namespace std;
using i64=int64_t;
using big=__int128;
using count_t=unsigned long long;
constexpr int k=ARITY;
constexpr i64 unit=360000;
static i64 rational(i64 n,i64 d=1){
    assert(d>0 && unit%d==0);
    return n*(unit/d);
}
static big bgcd(big x,big y){
    assert(x>=0 && y>=0);
    while(y){big a=x%y;x=y;y=a;}
    return x;
}
using vec=array<i64,k>;
constexpr i64 vmax=i64(1)<<53;
constexpr i64 fmaxi=i64(1)<<52;
struct ray{
    vec v;
    i64 den;
    bitset<256> on;
    void normalize(){
        i64 g=0;
        for(auto x:v){assert(0<x);g=gcd(x,g);}
        den=0;
        for(auto &x:v){x/=g;assert(x<=vmax);den+=x;}
        assert(den>0 && den<=vmax);
    }
};
struct form{
    vec u;
    explicit form(i64 x=0){u.fill(x);}
    big at(const ray& p) const {
        big z=0;
        for(int i=0;i<k;i++)z+=big(u[i])*p.v[i];
        return z;
    }
    form div(int d) const{
        form a;
        for(int i=0;i<k;i++){assert(u[i]%d==0);a.u[i]=u[i]/d;}
        return a;
    }
};
static form operator+(form a,const form& b){
    for(int i=0;i<k;i++){a.u[i]+=b.u[i];assert(abs(a.u[i])<=fmaxi);}
    return a;
}
static form operator*(form a,int b){
    for(auto& x:a.u){x*=b;assert(abs(x)<=fmaxi);}
    return a;
}
static form operator-(const form&a,const form& b){return a+b*(-1);}
static form cst(i64 n,i64 d=1){return form(rational(n,d));}
static form coordinate(int i){
    form v;
    v.u.at(i)=unit;
    return v;
}
using cell=vector<ray>;
static cell chamber(i64 cut,i64 residual=0){
    // The last coordinate is 1-sum(x) as usual. In a projection it is the independent tail.
    cell p;
    for(int j=0;j<k;j++){
        ray r{};
        if(!residual){
            for(int i=0;i<k;i++)r.v[i]=(k-j)*cut+(i>=j?unit-k*cut:0);
        }else{
            int m=k-1;
            for(int i=0;i<m;i++)r.v[i]=max(1,m-j)*cut+(i>=j?unit-m*cut-residual:0);
            r.v[m]=j==m?unit-m*cut:(m-j)*residual;
        }
        for(int i=0;i<k;i++)r.on.set(i,i!=j);
        r.normalize();
        p.push_back(r);
    }
    return p;
}
static int signcell(const cell& p,const form& f){
    int s=0;
    for(auto& v:p){
        big x=f.at(v);
        if(x) {
            int z=x<0?-1:1;
            if(z==-s)return 0;
            s=z;
        }
    }
    return s?s:-1;
}
static pair<cell,cell> halves(const cell& p,form f,int label){
    // The label selects the new equality, independently of the side.
    assert(label<256);
    i64 g=0;
    for(i64 x:f.u)g=gcd(g,x);
    assert(g);
    for(auto& x:f.u)x/=g;
    cell pp,pm;
    vector<big> val;
    for(ray v:p){
        big x=f.at(v);
        val.push_back(x);
        if(!x)v.on.set(label);
        if(x>=0)pp.push_back(v);
        if(x<=0)pm.push_back(v);
    }
    for(size_t i=0;i<p.size();i++)if(val[i]>0){
        for(size_t j=0;j<p.size();j++)if(val[j]<0){
            auto common=p[i].on&p[j].on;
            if(common.count()<k-2)continue;
            // The least face containing both rays is an edge exactly in this case.
            bool edge=true;
            for(size_t t=0;t<p.size();t++)if(t!=i && t!=j && (common&p[t].on)==common){
                edge=false;break;
            }
            if(!edge)continue;
            big h=bgcd(val[i],-val[j]);
            big a=-val[j]/h,b=val[i]/h;
            assert(a<(big(1)<<70)&&b<(big(1)<<70)); // product < 2^123
            array<big,k> tmp;
            big d=0;
            for(int t=0;t<k;t++){
                tmp[t]=a*p[i].v[t]+b*p[j].v[t];
                d=bgcd(d,tmp[t]);
            }
            ray v{};
            v.on=common;
            v.on.set(label);
            for(int t=0;t<k;t++){
                assert(tmp[t]/d<=vmax);
                v.v[t]=i64(tmp[t]/d);
            }
            v.normalize();
            assert(!f.at(v));
            pp.push_back(v);pm.push_back(v);
        }
    }
    assert(pp.size()>=k && pm.size()>=k);
    return {move(pp),move(pm)};
}
using simplex=array<const ray*,k>;
using indices=vector<int>;
template<class Accept> void fan_walk(const cell& p,int labels,indices ids,int r,
                                     simplex& t,Accept& add){
    // Cone from a vertex to the opposite facets. Skip duplicate defining rows.
    int n=ids.size();
    if(n<r)return;
    if(n==r){
        for(int j=0;j<r;j++)t[j]=&p[ids[j]];
        add(t);
        return;
    }
    assert(r>1);
    int pivot=ids[0];
    for(int i:ids)if(p[i].on.count()>p[pivot].on.count())pivot=i;
    t[r-1]=&p[pivot];
    bitset<256> others;
    for(int i:ids)others|=p[i].on;
    others &= ~p[pivot].on;
    vector<indices> added;
    for(int i=0;i<labels;i++)if(others.test(i)){
        indices sub;
        for(int j:ids)if(p[j].on.test(i))sub.push_back(j);
        if(int(sub.size())<r-1)continue;
        if(find(added.begin(),added.end(),sub)!=added.end())continue;
        added.push_back(sub);
        fan_walk(p,labels,move(sub),r-1,t,add);
    }
}
template<class Accept> void triangulate(const cell& p,int labels,Accept& add){
    simplex t;
    indices ids(p.size());
    iota(ids.begin(),ids.end(),0);
    fan_walk(p,labels,move(ids),k,t,add);
}
