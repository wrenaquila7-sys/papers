#pragma once
#include "core.h"
// affine form c+dx X+dy Y+dz Z for |X|,|Y|,|Z|<=1; coefficients are intervals
struct Aff{
    I c,x,y,z;
    Aff(double a=0):c(a){}
    Aff(I c,I x=0,I y=0,I z=0):c(c),x(x),y(y),z(z){}
    double lin()const{return (x.mag()+y.mag()+z.mag())*up;}
    I range()const{return c.widen(lin());}
    Aff widen(double e)const{return {c.widen(e),x,y,z};}
};
inline I operator*(double a,I b){return I(a)*b;}
inline I operator*(I a,double b){return a*I(b);}
inline I operator/(I a,double b){return a/I(b);}
inline Aff operator+(Aff a,Aff b){return {a.c+b.c,a.x+b.x,a.y+b.y,a.z+b.z};}
inline Aff operator-(Aff a){return {-a.c,-a.x,-a.y,-a.z};}
inline Aff operator-(Aff a,Aff b){return a+(-b);}
inline Aff operator*(Aff a,Aff b){
    return {(a.c*b.c).widen(a.lin()*b.lin()*up),a.x*b.c+a.c*b.x,a.y*b.c+a.c*b.y,a.z*b.c+a.c*b.z};
}
inline Aff operator*(double a,Aff b){return {a*b.c,a*b.x,a*b.y,a*b.z};}
inline Aff operator*(Aff b,double a){return a*b;}
inline Aff operator*(I a,Aff b){return {a*b.c,a*b.x,a*b.y,a*b.z};}
inline Aff operator*(Aff b,I a){return a*b;}
inline Aff inv(Aff a){
    I u=inv(a.c),v=-(u*u);
    double l=a.lin();
    return {u.widen(l*l*v.mag()*inv(a.range()).mag()*up),v*a.x,v*a.y,v*a.z};
}
inline Aff operator/(Aff a,Aff b){return a*inv(b);}
inline Aff operator/(Aff a,double b){return a*inv(I(b));}
inline void operator+=(Aff& a,Aff b){a=a+b;}
inline void operator-=(Aff& a,Aff b){a=a-b;}
inline void operator*=(Aff& a,Aff b){a=a*b;}
inline Aff power(Aff a,int j){
    Aff y(1);for(int i=0;i<j;i++)y*=a;return y;
}
inline Aff ax(I a){return Aff(a.m,a.r);}
inline Aff ay(I a){return Aff(a.m,0,a.r);}
inline Aff az(I a){return Aff(a.m,0,0,a.r);}
void cheba(Aff x,Aff *v,int n){
    I a=x.c;I T[NR],T1[NR];
    T[0]=1;T[1]=a;T1[1]=1;
    for(int i=2;i<n;i++){T[i]=2*a*T[i-1]-T[i-2];T1[i]=2*T[i-1]+2*a*T1[i-1]-T1[i-2];}
    double k=x.lin();
    for(int i=0;i<n;i++){
        I er=I(i*i)*(i*i-1)/6*k*k;
        v[i]=Aff(T[i].widen(er.mag()),T1[i]*x.x,T1[i]*x.y,T1[i]*x.z);
    }
}
struct Param{
    Aff L,H[D+1],C[D+1],B[D+1];
    Param(Aff t,Aff r){
        Aff x[NR],y[NT],w[ND]={};
        cheba(((r*100-200)*2)/45-1,x,NR);cheba(t*70-1,y,NT);
        for(int i=0;i<NR;i++)for(int j=0;j<NT;j++){
            Aff z=x[i]*y[j];
            for(int k=0;k<ND;k++)w[k]+=z*co[i][j][k];
        }
        L=w[0];for(int j=0;j<=D;j++){H[j]=w[1+j];C[j]=w[2+D+j];B[j]=w[3+2*D+j];}
        H[0]=H[0].widen(hc);C[0]=C[0].widen(cc);
    }
};
struct AInt {
    Aff t,q[D+5][D+5]={};
    AInt(Aff t):t(t){
        Aff s=stir(t).widen(2e-25);
        Aff y(1);
        assert(s.range().mag()<.05);
        for(int j=12;j>=1;j--)y=1+y*s/j;
        q[0][0]=SQ*y.widen(1e-25)/(1-t);q[1][0]=PI/2/(1-t)/q[0][0];
        for(int m=1;m<=D+4;m++){
            Aff u=inv(1+t*(m-2));
            if(m>=2)q[m][0]=q[m-2][0]*(1+t*(m-3))*u;
            q[m][1]=u;
            for(int j=2;j<=m;j++)q[m][j]=(j-1)*q[m-2][j-2]*u;
        }
    }
    void coeff(int m,int j,Aff *w,int ord){
        w[0]=q[m][j];w[1]=-(1+m*t)*q[m+2][j+1];
        for(int l=0;l+2<=ord;l++)
            w[l+2]=w[l]*(1+(m-j+l-1)*t)*(j+l+1)/((l+1)*(l+2));
    }
};
I evaluate(const Aff *a,int n,I x){
    Aff b=a[n];for(int k=n-1;k>=0;k--)b=b*x+a[k];
    return b.range();
}
