// Bounds on raw equations and T derivatives on the real interpolation grids.
#include "iv80.h"
constexpr int J=180, LEN=J+D+4;
using Poly=std::array<I,LEN>;
struct Res {
    Poly f,g,b;
};
Res residual(I t,I r,Coeff h){
    // f=M (F-1-bias(T-.89)^2), g=partial_x of the same expression at x=U T.
    Integrals p(t,true);
    I U=(r*r-1)/r/(1-t), rt=r*t;
    I powers[J+1]={1},q[J+2];
    for(int j=1;j<=J;j++)powers[j]=powers[j-1]*U;
    Res z{};
    I a(1); // L (1-t*x^2)^(-(1-t)/(2*t))
    for(int j=0;j<=J+1;j+=2){
        if(j<=J)z.f[j]+=h.L*a*powers[j];
        if(j)z.g[j-1]+=h.L*a*j*powers[j-1];
        a*= (1+(j-1)*t)/(j+2);
    }
    for(int m=0;m<=D+1;m++)for(int j=0;j<=m;j++){
        // coefficient of M_{m,j} T^(m-j) in S^m is binom(m,j) (rt)^j
        // and of M_{m,j} T^(m-j) in Y S^(m-1) is r binom(m-1,j-1)(rt)^(j-1).
        I zs=comb(m,j)*ipow(rt,j), ys;
        if(j>0)ys=comb(m-1,j-1)*ipow(rt,j-1)*r;
        I v,w,b;
        if(m>0){
            v=-(zs-ys)*h.H[m-1];
            w=-(comb(m-1,j)*ipow(rt,j)*r)*h.C[m-1];
            b=ys*h.C[m-1];
        }
        if(m<=D)b-=zs*h.B[m];
        p.coeff(m,j,q,J+1);
        const I off=I(89)/100;
        I ff[3]={1+BIAS*off*off,-2*BIAS*off,BIAS};
        for(int l=0;l<=J;l++){
            I m0=q[l]*powers[l],mx=(l+1)*q[l+1]*powers[l];
            int k=m-j+l;
            z.f[k]+=v*m0;
            z.g[k]+=v*mx; if(m>j)z.g[k-1]+=w*m0;
            z.b[k]+=b*m0;
            if(!m)for(int e=0;e<3;e++){
                z.f[k+e]-=ff[e]*m0;
                z.g[k+e]-=ff[e]*mx;
            }
        }
    }
    return z;
}
I pw[LEN][LEN];
void prepare(){
    // t^i as a sum of T_j(2t-1) with nonnegative coefficients
    pw[0][0]=1;
    for(int i=1;i<LEN;i++)
        for(int j=0;j<i;j++){
            pw[i][j]+=.5*pw[i-1][j];
            pw[i][std::abs(j-1)]+=.25*pw[i-1][j];
            pw[i][j+1]+=.25*pw[i-1][j];
        }
}
void measure(const Poly&x,long double *v,int derivatives){
    I rad[3]={},sum[3]={};
    // interval radii kept separately before transforming, cost of Cheb derivatives otherwise
    for(int i=0;i<LEN;i++){
        I y(x[i].r);
        for(int k=0;k<=derivatives;k++){rad[k]+=y;y*=i-k;}
    }
    for(int j=0;j<LEN;j++){
        I t;
        for(int i=j;i<LEN;i++)t+=pw[i][j]*x[i].m;
        I y(t.mag());
        for(int k=0;k<=derivatives;k++){
            sum[k]+=y;
            y*=I(2*(j*j-k*k))/(2*k+1);
        }
    }
    for(int k=0;k<=derivatives;k++)record(v[k],(sum[k]+rad[k]).hi());
}
int main(int argc,char**argv){
    prepare();
    int m=argc>1?atoi(argv[1]):192;
    bool control=argc>2;
    long double a[7]={};
    I l1;
    for(auto& c:co)for(auto& d:c)for(double x:d)l1+=ab(x);
    printf("coefficient l1 %.12Lg, M %d, control %d\n",l1.hi(),m,control);fflush(stdout);
    assert(l1.hi()<12&&D==24&&NR==16&&NT==16);
    for(int i=0;i<=m;i++)for(int j=0;j<=m;j++){
        I r=I(2)+(I(45)/200)*(1+cospi(i,m)),t=(1+cospi(j,m))/70;
        Coeff h=grid(i,m,j,m);
        if(control)h.C[1]+=I(1)/1000;
        auto z=residual(t,r,h);
        measure(z.f,a,2);measure(z.g,a+3,1);measure(z.b,a+5,1);
    }
    bool ok=true;
    double tol[]={7.42e-13,7.30e-11,1.322e-8,8.62e-12,1.70e-9,4.36e-12,2.32e-10};
    for(int j=0;j<7;j++) {
        printf("%d max %.12Lg tolerance %.8g\n",j,a[j],tol[j]);
        if(!(a[j]<tol[j]))ok=false;
    }
    puts(ok?"PASS":"REFUSED");
    return ok?0:1;
}
