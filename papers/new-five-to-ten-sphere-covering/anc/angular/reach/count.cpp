#include "core.h"
int main(){
    double min=100;
    for(int i=0;i<400;i++){
        I t=part(i,400)/35;
        I r=I(245)/100;
        auto h=params(t,r);
        I z=(1-I(1)/100000)*2*wallis(t)/h.L;
        assert(z.lo()>36.125);
        min=std::min(min,z.lo());
    }
    printf("regular endpoint per vertex at least %.10g\n",min);
    puts("PASS");
}
