// Piecewise-affine evaluator of the scores in the paper. All results have the common unit 360000.
// Only full-dimensional cells matter. On them strict inequalities can replace non-strict ones.
#pragma once
#include "cells.hpp"
struct ambiguous{int wall;};
struct expr{
    int test,yes,no;
    form val;
    count_t last;
};
struct engine {
    cell initial;
    vector<form> walls;
    vector<int> sign;
    vector<int> history;
    vector<expr> nodes;
    map<vec,int> ids,flat;
    map<array<int,3>,int> exprs;
    map<vector<int>,int> mark_cache;
    i64 delta,cut;
    int projected;
    int top;
    engine(i64 d,int target):delta(d),cut(rational(1,9)-d/2),projected(target){
        static_assert(CODE==836 || CODE==180);
        assert(d==CODE && cut>unit/10);
        assert(!projected || (k==5 && projected>=6 && projected<=9));
        initial=chamber(cut,target?(target-k+1)*cut:0);
        int z=atom(form());
        assert(z==0);
        top=build();
    }
    form share(int mask){
        form t;
        for(int i=0;i<k;i++)if(mask&(1<<i)) t.u[i]=unit;
        return t;
    }
    int atom(const form& f){
        auto [it,created]=flat.emplace(f.u,int(nodes.size()));
        if(created)nodes.push_back({-1,0,0,f,0});
        return it->second;
    }
    int branch(int op,int y,int n){
        auto [it,created]=exprs.emplace(array<int,3>{op,y,n},int(nodes.size()));
        if(created)nodes.push_back({op,y,n,form(),0});
        return it->second;
    }
    int pick(form t,int y,int n){
        if(y==n)return y;
        int g=0;
        for(i64 x:t.u){assert(abs(x)<(i64(1)<<30));g=gcd(g,(int)x);}
        if(!g)return n;
        for(i64& x:t.u)x/=g;
        auto [it,created]=ids.emplace(t.u,int(walls.size()));
        int id=it->second;
        if(created){walls.push_back(t);sign.push_back(signcell(initial,t));}
        if(sign[id])return sign[id]>0?y:n;
        return branch(id,y,n);
    }
    int add(int a,int b){
        if(!a)return b;
        if(!b)return a;
        if(nodes[a].test==-1 && nodes[b].test==-1)return atom(nodes[a].val+nodes[b].val);
        return branch(-2,a,b);
    }
    int times(int x,int n){
        if(!n||!x)return 0;
        if(n==1)return x;
        if(nodes[x].test==-1)return atom(nodes[x].val*n);
        return branch(-3,x,n);
    }
    int sub(int a,int b){return add(a,times(b,-1));}
    int all(vector<form> tests,int y,int n){
        for(auto t=tests.rbegin();t!=tests.rend();++t)y=pick(*t,y,n);
        return y;
    }
    int hinge(form t,int u,int v=1){return pick(t,atom((t*u).div(v)),0);}
#if CODE == 836
    // s = .10995, limiting tests, zero tightening
    int pair_value(form x){
        auto line=[&](int m,int n,int value,int slope){
            return atom(cst(value,10000)+((x-cst(m,n))*slope).div(100));
        };
        int z=line(45,100,11844,43);
        z=pick(cst(45,100)-x,line(4,10,10721,225),z);
        z=pick(cst(4,10)-x,line(39,100,11197,-475),z);
        z=pick(cst(39,100)-x,line(37,100,6023,1378),z);
        z=pick(cst(37,100)-x,line(365,1000,5271,-2470),z);
        z=pick(cst(365,1000)-x,0,z);
        z=pick(cst(1,3)-x,line(3,10,1496,-388),z);
        z=pick(cst(3,10)-x,line(28,100,0,748),z);
        return pick(x-cst(28,100),z,0);
    }
    int triple_value(form x,form y,form z){
        int a=atom(cst(-3414,10000)-(x*1273).div(1000)+(y*1939).div(1000));
        int b=atom(cst(27723,10000)-(x*7092).div(1000)-(y*5681).div(1000));
        b=add(b,hinge(x-cst(9,40),868,100));
        b=add(b,hinge(y-cst(7,20),618,100));
        b=add(b,hinge(cst(47,100)-z,802,100));
        b=add(b,hinge(z-cst(27,50),-574,100));
        b=all({y-cst(7,25),cst(39,100)-y,cst(7,25)-x,z-cst(2,5)},b,0);
        return all({cst(1,4)-y,cst(3,5)-z},a,b);
    }

    int visible(const vector<int>& ids,form w,int yes,int no){
        int n=ids.size();
        int l=no;
        form d(0),j=w*2-cst(1);
        // A group of three shares cannot lie below 11/36 in these runs.
        assert(3*cut>rational(11,36));
        for(int subset=(1<<n)-2;subset>0;--subset){
            if(__builtin_popcount((unsigned)subset)>2) continue;
            int mask=0;
            for(int t=0;t<n;t++)if(subset&(1<<t))mask|=ids[t];
            form v=share(mask),h=v-j;
            vector<form> ts={h-d,cst(1,6)-h-d,cst(11,36)-v-d,cst(1)+form(cut)-j-v*3-d,w-v-j-d};
            for(int t=0;t<n;t++)if(subset&(1<<t))ts.push_back(share(ids[t])-h-d);
            l=all(ts,yes,l);
        }
        l=all({w-cst(11,20)-d,cst(23,36)-w-d},l,no);
        return pick(cst(1)+form(cut)-w*2-d,yes,l);
    }
#else
    // Trial with d = 1/2000
    int pair_value(form x){
        return add(pick(x-cst(37,100),atom(x*13-cst(21,5)),0),
                   add(hinge(x-cst(2,5),-19,2),hinge(x-cst(9,20),-2)));
    }
    int triple_value(form x,form y, form z){
        int b=atom(cst(9,4)-(x*55).div(8)-(y*17).div(4));
        b=add(b,hinge(x-cst(9,40),37,4));
        b=add(b,hinge(y-cst(7,20),19,4));
        b=add(b,hinge(cst(47,100)-z,15,2));
        b=add(b,hinge(z-cst(27,50),-9,2));
        b=all({y-cst(7,25),cst(39,100)-y,cst(7,25)-x,z-cst(2,5)},b,0);
        return all({cst(1,4)-y,cst(3,5)-z},atom(y*5-cst(5,4)),b);
    }
    int visible(const vector<int>& ids,form w,int yes,int no){
        int n=ids.size();
        int l=no;
        form d(delta),j=w*2-cst(1);
        // A group of three shares cannot lie below 11/36 in these runs.
        assert(3*cut>rational(11,36));
        for(int subset=(1<<n)-2;subset>0;--subset){
            if(__builtin_popcount((unsigned)subset)>2) continue;
            int mask=0;
            for(int t=0;t<n;t++)if(subset&(1<<t))mask|=ids[t];
            form v=share(mask),h=v-j;
            vector<form> ts={h-d,cst(1,6)-h-d,cst(11,36)-v-d,cst(10,9)-j-v*3-d,w-v-j-d};
            for(int t=0;t<n;t++)if(subset&(1<<t))ts.push_back(share(ids[t])-h-d);
            l=all(ts,yes,l);
        }
        l=all({w-cst(5,9)-d,cst(23,36)-w-d},l,no);
        return pick(cst(10,9)-w*2-d,yes,l);
    }
#endif
    int mark(const vector<int>& y){
        if(auto it=mark_cache.find(y);it!=mark_cache.end())return it->second;
        int n=y.size(),rem=(1<<k)-1;
        assert(n>=1 && n<=4);
        for(int z:y){assert(z && (rem&z)==z);rem^=z;}
        assert(rem);
        form first=share(y[0]),r=share(rem);
        int target=n==1 ? pair_value(first) : n==2 ? triple_value(first,share(y[1]),r) : 0;
        vector<int> x=y;
        x.push_back(rem);
        int lower=raw(x,n-1);
        int price=visible(y,cst(1)-r,sub(target,lower),0);
        price=pick(r-share(y.back()),price,0);
        mark_cache.emplace(y,price);
        return price;
    }
    int raw(const vector<int>& y,int upto){
        int a=atom(cst(1)),n=y.size();
        for(int j=1;j<=upto;j++)for(int t=1;t<(1<<n);t++){
            if(__builtin_popcount((unsigned)t)!=j)continue;
            vector<int> v;
            for(int i=0;i<n;i++)if(t&(1<<i))v.push_back(y[i]);
            a=add(a,mark(v));
        }
        return a;
    }
    int build(){
        vector<int> x;
        for(int i=0;i<k;i++)x.push_back(1<<i);
        if(projected){
            // sum over four-subsets of the following projected charge / 1260.
            x.pop_back();
            int K=projected;
            int a=0;
            for(int t=0;t<16;t++){
                vector<int> y;
                for(int i=0;i<4;i++)if(t&(1<<i))y.push_back(x[i]);
                int d=1;
                for(int i=0;i<4-int(y.size());i++)d=d*(K-(int)y.size()-i)/(i+1);
                assert((420%d)==0 || K==9);
                int m=y.empty()?atom(cst(1)):mark(y);
                a=add(a,times(m,1260/d));
                assert(1260%d==0);
            }
            return a;
        }
        if(k<=5){
            int fallback=raw(x,k-2);
            int y=k==2?pair_value(share(1)):k==3?triple_value(share(1),share(2),share(4)):0;
            x.pop_back();
            return visible(x,cst(1)-share(1<<(k-1)),y,fallback);
        }
        return raw(x,4);
    }
    count_t serial=0;
    const form& value(int id,const cell& p){
        expr &e=nodes[id];
        if(e.test==-1 || e.last==serial)return e.val;
        if(e.test==-2){form a=value(e.yes,p);e.val=a+value(e.no,p);}
        else if(e.test==-3)e.val=value(e.yes,p)*e.no;
        else{
            int &s=sign[e.test];
            if(!s){
                s=signcell(p,walls[e.test]);
                if(!s)throw ambiguous{e.test};
                history.push_back(e.test);
            }
            e.val=value(s>0?e.yes:e.no,p);
        }
        e.last=serial;
        return e.val;
    }
    count_t leaves=0,zero=0,nverts=0,ntri=0,ncross=0;
    int depth=0,maxv=0;
    template<class Price> void partition(const cell& p,int label,Price& cost){
        depth=max(depth,label-k);
        maxv=max(maxv,int(p.size()));
        serial++;
        size_t pos=history.size();
        try{
            form f=value(top,p);
            leaves++;
            nverts+=p.size();
            if(f.u==vec{})zero++;
            cost(p,label,f,*this);
        }catch(const ambiguous& e){
            auto split=halves(p,walls[e.wall],label);
            sign[e.wall]=1;partition(split.first,label+1,cost);
            sign[e.wall]=-1;partition(split.second,label+1,cost);
            sign[e.wall]=0;
        }
        while(history.size()>pos){
            sign[history.back()]=0;
            history.pop_back();
        }
    }
    void info(){
        printf("k %d code %ld/%ld projected %d nodes %zu walls %zu marks %zu\n",
               k,(long)delta,(long)unit,projected,nodes.size(),walls.size(),mark_cache.size());
        fflush(stdout);
    }
    void report(){
        printf("cells %llu zero %llu verts %llu maxv %d depth %d signcuts %llu pieces %llu\n",
               leaves,zero,nverts,maxv,depth,ncross,ntri);
        fflush(stdout);
    }
};
