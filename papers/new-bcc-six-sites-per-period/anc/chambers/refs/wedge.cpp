// Exact integration of a fixed barycentric assignment for two opposite edges.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
using namespace std;
#ifdef NDEBUG
#error Keep assertions
#endif
using Z=long long;
static_assert(sizeof(Z)>=8);
Z m;
Z moment(Z k,Z r){
    assert(0<=k&&k<m&&1<=r&&r<=3);
    return 20*k*k+10*k*r+r*(r+1);
}
int main(){
    Z A,B,S,T;
    while(scanf("%lld%lld%lld%lld%lld",&m,&A,&B,&S,&T)==5){
        assert(1<=m&&m<=192);
        assert(min({A,B,S,T})>=0&&max({A,B,S,T})<=4000000);
        // individual moment <=20m^2; all trial costs in [0,6*20m^2*4000000].
        const Z den=80*m*m;
        Z n=0,p=0,q=0,h=0,u=0;
        array<int,3> r={1,2,3};
        do {
            for(Z i=0;i<m;i++){
                Z y=moment(i,r[0]),Y=moment(m-1-i,4-r[0]);
                for(Z j=i+(r[0]>r[1]);j<m;j++){
                    Z t=4*moment(j,r[1]),s=4*moment(m-1-j,4-r[1]);
                    for(Z k=j+(r[1]>r[2]);k<m;k++){
                        Z z=moment(k,r[2]),Z1=moment(m-1-k,4-r[2]);
                        Z a=A*z+B*y+S*t,b=A*Z1+B*Y+S*s;
                        if(min(a,b)>T*den)u+=den;
                        else if(a<=b){p+=z;q+=y;h+=t;}
                        else {p+=Z1;q+=Y;h+=s;}
                        n++;
                    }
                }
            }
        } while(next_permutation(r.begin(),r.end()));
        assert(n==m*m*m);
        assert(n*den<=22000000000000LL);
        printf("%lld %lld %lld %lld %lld\n",p,q,h,u,n*den);
        fflush(stdout);
    }
}
