// Integer verifier for complete edge cycles in the ring relaxation of
// Lan Light, augmented by a second common strong-face label. See SOURCES.md.
// Prices and phase terms are exact in units of 1/(1440 * 2^30).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Use assertions
#endif
using Z=int64_t;
constexpr Z unit=Z(1)<<30, den=1440*unit, inf=Z(1)<<58;
constexpr int k5=1, N=4;
constexpr int cuts[]={-100,94,160,227,290,353,500};
Z knot[26][60],p[26][181],phase[3][27],U[359],F[359];
Z prefix[N][7][361];
int knots[60],H[27],lo[27],th[37];
struct Edge{int m,count; Z cost;};
vector<Edge> A[N][N];
Z direct(int k,int a,int b,int m){
    int n=(a>>1)+(b>>1),u=(a&1)+(b&1);
    return p[k+3*u][m]+(n?p[18+2*u+n-1][m]:0);
}
Z mixed(int k,int a,int m){
    return p[9+k+3*(a&1)][m]+(a>1?p[24+(a&1)][m]:0);
}
Z solve(int j,int k){
    int states=th[j]&&k==k5?4:2;
    int K=k+4;
    Z answer=inf;
    for(int z=0;z<=358;z++){
        U[z]=z?inf:0;
        for(int t=1;t<=min(180,z);t++)U[z]=min(U[z],U[z-t]+p[15+k][t]);
        F[z]=U[z];
        for(int i=0;i<27;i++)F[z]+=phase[k][i]*(1440/(2*H[i]))*min(z,2*H[i]);
    }
    for(int a=0;a<states;a++)for(int b=0;b<states;b++){
        vector<Edge>& v=A[a][b];v.clear();
        Z ends[359];
        fill_n(ends,359,inf);
        for(int t=1;t<=179;t++)for(int w=1;w<=179;w++)
            ends[t+w]=min(ends[t+w],mixed(k,a,t)+mixed(k,b,w));
        for(int m=34;m<=360;m++){
            Z weak=inf;
            for(int z=max(0,m-358);z<=m-2;z++)weak=min(weak,ends[m-z]+F[z]);
            if(m==360&&a==b&&K==4)answer=min(answer,weak);
            if(m>326)continue;
            Z q[7];fill_n(q,7,inf);
            if(m<=132-((a>>1)+(b>>1))*(66-th[j]))q[1]=direct(k,a,b,m);
            for(int c=1;c<=6;c++)for(int h:{(j+1)/2-9,j/2-8})
                if(cuts[c-1]+h<=m&&m<=cuts[c]+h)q[c]=min(q[c],weak);
            for(int c=1;c<=6;c++)if(q[c]!=inf){
                assert(34*c<=m&&m<=132*c);
                v.push_back({m,c,q[c]});
            }
        }
    }
    for(int first=0;first<states;first++){
        for(auto &u:prefix)for(auto &h:u)fill_n(h,361,inf);
        prefix[first][0][0]=0;
        for(int s=0;s<=326;s++)for(int c=0;c<=6;c++)for(int a=0;a<states;a++){
            Z x=prefix[a][c][s];if(x==inf)continue;
            for(int b=0;b<states;b++)for(auto e:A[a][b]){
                if(s+e.m>360)break;
                int l=min(6,c+e.count);
                Z &ref=prefix[b][l][s+e.m];ref=min(ref,x+e.cost);
            }
        }
        for(int h=1;h<=6;h++)if(max(4,h)==K)answer=min(answer,prefix[first][h][360]);
    }
    return answer;
}
void check_end(ifstream &f){string tmp;assert(f&&!(f>>tmp)&&f.eof());}
int main(int argc,char**argv){
    assert(argc==2||argc==4);
    ifstream base(argv[1]),ext,flags;
    if(argc==4){
        flags.open(argv[2]);ext.open(argv[3]);
        for(int &h:th){assert(flags>>h);assert(0<=h&&h<=66);}
        check_end(flags);
    }
    for(Z v:{Z(37),Z(60),Z(27),unit}){Z z;assert(base>>z);assert(z==v);}
    for(int i=0;i<60;i++){
        assert(base>>knots[i]);assert(0<=knots[i]&&knots[i]<=180);
        if(i)assert(knots[i]>knots[i-1]&&1440%(knots[i]-knots[i-1])==0);
    }
    assert(knots[0]==0&&knots[59]==180);
    for(int i=0;i<27;i++){
        assert(base>>H[i]>>lo[i]);assert(0<H[i]&&H[i]<=70&&0<=lo[i]&&lo[i]<=70-H[i]&&1440%(2*H[i])==0);
    }
    Z worst=inf,slope=0;
    for(int j=0;j<37;j++){
        for(int val:{j,34,132,1,179,34,326}){int z;assert(base>>z);assert(z==val);}
        for(int i=0;i<26;i++){
            for(Z &x:knot[i]){
                if(i<18){assert(base>>x);}else if(argc==4){assert(ext>>x);assert(th[j]||!x);}else x=0;
                assert(-unit/2<=x&&x<=unit/2);
                if(i>=15&&i<18)assert(x>=0);
            }
            for(int r=1;r<60;r++){
                int l=knots[r-1],h=knots[r];
                for(int m=l;m<=h;m++)p[i][m]=(1440/(h-l))*(knot[i][r-1]*(h-m)+knot[i][r]*(m-l));
            }
        }
        for(int k=0;k<3;k++){
            assert(p[15+k][0]==0&&p[15+k][180]==0);
            Z bound=0;
            for(int i=1;i<59;i++){
                int d=min(knots[i],180-knots[i]);
                bound=max(bound,(knot[15+k][i]+d-1)/d);
            }
            for(int i=0;i<27;i++){
                Z &w=phase[k][i];assert(base>>w);assert(0<=w&&w<=unit/2&&(!w||(3<=j&&j<=23)));
                bound+=(w+2*H[i]-1)/(2*H[i]);
            }
            slope=max(slope,bound);
        }
        cout<<"STATION "<<j;
        for(int k=0;k<3;k++){
            Z r=solve(j,k);assert(r!=inf);
            worst=min(worst,r);cout<<' '<<r;
        }
        cout<<endl;
    }
    check_end(base);if(argc==4)check_end(ext);
    // The tent bound on II charges in radians is less than 1/2.
    assert(360*100*slope<314*unit);
    cout<<"MINIMUM "<<worst<<" / "<<den<<" SLOPE_DEGREE "<<slope<<" / "<<unit<<endl;
    assert(worst>=0);
}
