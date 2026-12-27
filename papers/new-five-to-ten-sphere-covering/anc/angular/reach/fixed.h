#pragma once
#include "translate.h"
#include <map>
// Uniform in a t-cell. Taylor-expand in normalized t then shift the truncated
// x polynomial to x-1, leaving the analytic tail allowance unchanged.
struct Fixed {
    Aff poly[3][O+1];
    Fixed(I t0) {
        Taylor p(t0);
        Jet a[3][O+1];
        for(int j=0;j<2;j++)p.coeff(j,0,a[j],O);
        Jet s=stir(p.t),v;
        for(int i=12;i>=0;i--)v=v*p.t*p.t+Jet(logc[i]*(1-(1<<(2*i+2))));
        Jet y(1),e(1);
        for(int i=5;i>0;i--)y=1+y*s*s/((2*i)*(2*i+1));
        for(int i=12;i>0;i--)e=1+e*s/i;
        a[2][0]=SQ*(2*y*v+e/(1-p.t));
        a[2][0].v[0]=a[2][0].v[0].widen(1.e-16);
        for(int i=0;i+2<=O;i++)
            a[2][i+2]=(a[2][i]*(1+(i-1)*p.t)-a[1][i])/(i+2);
        for(int j=0;j<=2;j++){
            for(int i=O;i>0;i--)for(int k=i-1;k<O;k++)a[j][k]=a[j][k]+a[j][k+1];
            for(int k=0;k<=O;k++)poly[j][k]=a[j][k].limit();
        }
    }
    Aff eval(int j,Aff x)const{
        assert(x.range().mag()<2.22);
        x-=1;Aff s=poly[j][O];
        for(int i=O-1;i>=0;i--)s=s*x+poly[j][i];
        return s.widen(j==2?1.e-15:2.e-11);
    }
};
const Fixed& get(I t0){
    static std::map<std::pair<double,double>,Fixed> a;
    return a.try_emplace(std::make_pair(t0.m,t0.r),t0).first->second;
}
