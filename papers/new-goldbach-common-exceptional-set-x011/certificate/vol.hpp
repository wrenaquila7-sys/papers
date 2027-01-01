// Exact determinant, outward volume factors |det| / product of the row sums.
// No floating-point operations. Range of ARITY is 2 through 6.
#pragma once
#include "cells.hpp"
using small=uint64_t;
using wide=unsigned __int128;
static_assert(k>=2 && k<=6 && sizeof(small)==8);
constexpr int vbits=68;
struct factor {big lo,hi;};
struct limb{
    array<small,6> d;
    limb(small n=0):d{n}{}
    void product(const limb& a,small b){
        wide carry=0;
        for(int j=0;j<6;j++){
            wide u=wide(a.d[j])*b+carry;
            d[j]=small(u);carry=u>>64;
        }
    }
    void change(const limb& a, bool neg){
        wide carry=neg;
        for(int j=0;j<6;j++){
            wide u=wide(d[j])+(neg ? ~a.d[j]:a.d[j])+carry;
            d[j]=small(u);carry=u>>64;
        }
    }
    pair<small,int> mantissa() const {
        int j=5;
        while(j>=0 && !d[j])j--;
        if(j<0)return {0,0};
        int offset=64-__builtin_clzll(d[j])-56;
        small u=offset>=0?d[j]>>offset:
            (d[j]<<(-offset)) | (j ? d[j-1]>>(64+offset):0);
        assert((u>>55)==1);
        return {u,64*j+offset};
    }
};
template<class T> static T det(const simplex& t){
    T a[1<<k];
    a[0]=1;
    for(unsigned mask=1;mask<(1<<k);mask++){
        int row=__builtin_popcount(mask)-1;
        bool neg=(row&1);
        T acc=0;
        for(unsigned s=mask;s;s&=s-1){
            int j=__builtin_ctz(s);
            const T &b=a[mask^(1<<j)];
            small c=t[row]->v[j];
            if constexpr(is_same_v<T,wide>){
                wide p=b*c;
                acc+=neg?-p:p;
            }else{
                limb x;
                x.product(b,c);
                acc.change(x,neg);
            }
            neg=!neg;
        }
        a[mask]=acc;
    }
    return a[(1<<k)-1];
}
static factor volume(const simplex& t){
    limb num,den;
    int bits=0;
    for(auto v:t)bits+=64-__builtin_clzll(v->den);
    if(bits<=127){
        wide b=1;
        for(auto v:t)b*=v->den;
        den.d[0]=small(b);den.d[1]=small(b>>64);
        wide a=det<wide>(t);
        if(a>>127)a=-a;
        num.d[0]=small(a);num.d[1]=small(a>>64);
    }else{
        limb b=1;
        for(auto v:t)b.product(b,v->den);
        den=b;
        limb a=det<limb>(t);
        if(a.d[5]>>63)num.change(a,true);else num=a;
    }
    auto [p,n]=num.mantissa();
    if(!p)return {0,0};
    auto [q,m]=den.mantissa();
    assert(q && n<=m);
    int b=vbits+n-m;
    if(b<0)return {0,1};
    return {(big(p)<<b)/(q+1),((big(p+1)<<b)+q-1)/q};
}
static string decimal(big value){
    if(value<0)return "-"+decimal(-value);
    string z;
    do{z.push_back(char('0'+value%10));value/=10;}while(value);
    reverse(z.begin(),z.end());
    return z;
}
constexpr int factorial(int n){return n==0?1:n*factorial(n-1);}
