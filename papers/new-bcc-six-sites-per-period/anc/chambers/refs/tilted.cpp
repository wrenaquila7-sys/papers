// Integrate five explicit assignments in sorted barycentric coordinates.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
using namespace std;
#ifdef NDEBUG
#error Need assertions
#endif
using Z=long long;
static_assert(sizeof(Z)>=8);
Z n;
Z product(Z i,Z r,Z j,Z s){
    assert(0<=i&&i<n&&0<=j&&j<n&&1<=r&&r<=3&&1<=s&&s<=3);
    return 20*i*j+5*(i*s+j*r)+min(r,s)*(max(r,s)+1);
}
Z sqr(Z i,Z r){return product(i,r,i,r);}
Z linear(Z i,Z r){return 20*i+5*r;}
int main(){
    Z A,B,S,a,X;
    while(scanf("%lld%lld%lld%lld%lld%lld",&n,&A,&B,&S,&a,&X)==6){
        assert(1<=n&&n<=192);
        assert(min({A,B,S,a,X})>=0&&max({A,B,S,a,X})<=4000000);
        Z N=20*n*n,M=4*N;
        Z count=0;
        array<Z,5> sum{},co={A,B,S,a,X};
        array<int,3> r={1,2,3};
        do{
            for(Z i=0;i<n;i++){
                Z y=n*linear(i,r[0]),yy=sqr(i,r[0]);
                for(Z j=i+(r[0]>r[1]);j<n;j++){
                    Z t=4*sqr(j,r[1]),s=4*sqr(n-1-j,4-r[1]);
                    for(Z k=j+(r[1]>r[2]);k<n;k++){
                        // y,z denote N times the mean coordinate. z = 1 - |lambda1-lambda2|.
                        Z z=n*linear(k,r[2]),zz=sqr(k,r[2]);
                        Z yz=product(i,r[0],k,r[2]),xy=y-yz,x=N-z,xx=N-2*z+zz;
                        for(Z d:{-1,1}){
                            Z best=a*M;
                            array<Z,5> price={0,0,0,M,0};
                            auto choose=[&](array<Z,5> h){
                                Z trial=0;
                                for(int u=0;u<5;u++)trial+=co[u]*h[u];
                                if(trial<best){best=trial;price=h;}
                            };
                            choose({zz,yy,t,0,-2*d*yz});
                            choose({4*N-4*z+zz,yy,t,0,2*d*(2*y-yz)});
                            choose({xx,N-2*y+yy,s,0,-2*d*(x-xy)});
                            choose({xx,N+2*y+yy,s,0,2*d*(x+xy)});
                            for(int u=0;u<5;u++)sum[u]+=price[u];
                            count++;
                        }
                    }
                }
            }
        }while(next_permutation(r.begin(),r.end()));
        assert(count==2*n*n*n);
        for(Z h:sum)printf("%lld ",h);
        printf("%lld\n",M*count);
    }
}
