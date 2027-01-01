#pragma once
#include "domain.hpp"
#include <algorithm>
#include <cassert>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#ifdef NDEBUG
#error This verification requires assertions
#endif
namespace Table37{
using L=std::int64_t;
constexpr int NS=37,NT=18,NA=181,NF=32;
constexpr int cuts[]={94,160,227,290,353};
constexpr L S=L(1)<<30;
struct Data{
 int na,nf,a[NA]{},h[NF]{},r[NF]{};
 L t[NS][NT][NA]{},p[NS][3][NF]{};
 int ma[NS]{},mx[NS]{};
 void read(const char*name){
    std::ifstream f(name);
    int ns=0;L scale=0;
    assert(f>>ns>>na>>nf>>scale);
    assert(ns==NS&&na>=2&&na<=NA&&nf>=0&&nf<=NF&&scale==S);
    for(int i=0;i<na;i++){
       assert(f>>a[i]);assert(a[i]>=0&&a[i]<=180);
       if(i)assert(a[i]>a[i-1]);
    }
    assert(a[0]==0&&a[na-1]==180);
    for(int i=0;i<nf;i++){
       assert(f>>h[i]>>r[i]);assert(h[i]>0&&r[i]>=0&&r[i]+h[i]<=70);
    }
    for(int j=0;j<NS;j++){
       int b=0,lo=0,lx=0,lb=0,ub=0;
       assert(f>>b>>lo>>ma[j]>>lx>>mx[j]>>lb>>ub);
       assert(b==j&&lo==Domain38::alo&&lx==1&&lb==Domain38::alo&&ub==360-Domain38::alo);
       assert(ma[j]==132&&mx[j]==179);
       for(int t0=0;t0<NT;t0++)for(int i=0;i<na;i++){
          L&x=t[j][t0][i];
          assert(f>>x);assert(-S/2<=x&&x<=S/2);
          if(t0>=15){assert(x>=0);if(i==0||i==na-1)assert(x==0);}
       }
       for(int k=0;k<3;k++)for(int i=0;i<nf;i++){
          L&x=p[j][k][i];
          assert(f>>x);assert(x>=0&&x<=S/2);
          if(j<3||j>23)assert(!x);
       }
    }
    std::string tail;assert(!(f>>tail)&&f.eof());
 }
};
}
