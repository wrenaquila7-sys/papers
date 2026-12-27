#define main archived_main
#include "tails.cpp"
#undef main
// Same cell, same depth both times. Only the row-cost bound changes.
int main(){
    int n=160, m=D==10?12:(D==17?24:40), np=D==10?40:(D==17?64:96);
    for(int i=n-1;i>=0;i--) for(int j=m-1;j>=0;j--){
        if(!check(i,n,j,m,np,false)) continue;
        row=0;
        if(!check(i,n,j,m,np,true)&&row>1){
            printf("MATCHED tail baseline accepts, tightened row fails on i=%d/%d j=%d/%d, ratio %.7g\n",i,n,j,m,row);
            return 0;
        }
    }
    return 1;
}
