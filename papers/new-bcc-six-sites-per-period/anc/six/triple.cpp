#include <bits/stdc++.h>
using namespace std;
using LL=long long;
using V=int;
constexpr int O=0,X=1,Y=64,Z=4096;
int x(V v){return ((v+32)&63)-32;}
int y(V v){return x((v-x(v))/Y);}
int z(V v){return (v-x(v)-Y*y(v))/Z;}
int par(V v){return (x(v)&1)+2*(y(v)&1)+4*(z(v)&1);}
V cross(V u,V v){return (y(u)*z(v)-z(u)*y(v))+(z(u)*x(v)-x(u)*z(v))*Y+(x(u)*y(v)-y(u)*x(v))*Z;}
int dot(V u,V v){return x(u)*x(v)+y(u)*y(v)+z(u)*z(v);}
int det(V u,V v,V w){return dot(cross(u,v),w);}
using S=vector<int>;
struct Shape{
    int n=0; int p[6]={};
    int operator[](int i)const{return p[i];}
    int &operator[](int i){return p[i];}
    Shape()=default;
    Shape(initializer_list<V> b){for(int j:b)p[n++]=j;}
    bool contains(int v)const{return find(p,p+n,v)!=p+n;}
    int size()const{return n;}
    V* begin(){return p;}
    V* end(){return p+n;}
    const V* begin()const{return p;}
    const V* end()const{return p+n;}
    bool operator<(const Shape &o)const{return n!=o.n ? n<o.n : lexicographical_compare(p,p+n,o.p,o.p+n);}
    bool operator==(const Shape &o)const{return n==o.n && equal(p,p+n,o.p);}
    Shape operator+(int d)const{auto q=*this;for(int&i:q)i+=d;return q;}
    Shape operator-(int d)const{return (*this)+(-d);}
    Shape norm()const{return n?(*this)-p[0]:*this;}
    Shape neg()const{auto q=*this;for(int i=0;i<n;i++)q[i]=-p[n-i-1];return q;}
};
ostream &operator<<(ostream&o,Shape t){
    o<<"[";for(int d:t)o<<"("<<x(d)<<","<<y(d)<<","<<z(d)<<")";return o<<"]";
}
#include "exact.h"
int big,anchor;
Shape U;
const double W2=36864./125;
const int MD=3*Z;
bool good[2*MD+1];
bool ok(int d){return abs(d)<MD&&good[MD+d];}
bool addable(const Shape&v,V t){
    for(int i=0;i<v.n;i++)if(!ok(t-v[i]))return false;
    for(int i=0;i<v.n;i++)for(int j=0;j<i;j++){
       V cr=cross(t-v[i],v[j]-v[i]);
       if(gcd(gcd(abs(x(cr)),abs(y(cr))),abs(z(cr)))!=1)return false;
       for(int k=0;k<j;k++)if(abs(dot(cr,v[k]-v[i]))>1)return false;
    }
    return true;
}
bool valid(const Shape&v){Shape t;for(int i:v){if(!addable(t,i))return false;t[t.n++]=i;}return true;}
int typ(const Shape& v){
    if(v.n==4 && !det(v[1]-v[0],v[2]-v[0],v[3]-v[0]))return 7;
    if(v.n==6 && v[0]+v[5]==v[1]+v[4] && v[0]+v[5]==v[2]+v[3])return 8;
    return v.n;
}
struct Pt {double a,b,c;Pt operator-(Pt t)const{return {a-t.a,b-t.b,c-t.c};}Pt operator+(Pt t)const{return {a+t.a,b+t.b,c+t.c};}Pt operator*(double t)const{return {a*t,b*t,c*t};}};
Pt pt(V w){return {double(x(w)),double(y(w)),double(z(w))};}
struct Gram{
    double aa=0,bb=0,cc=0,ab=0,bc=0,ca=0;
    void add(Pt p,double w){auto [a,b,c]=p;aa+=a*a*w;bb+=b*b*w;cc+=c*c*w;ab+=a*b*w;bc+=b*c*w;ca+=c*a*w;}
    Gram adj()const{return {bb*cc-bc*bc,aa*cc-ca*ca,aa*bb-ab*ab,ca*bc-ab*cc,ca*ab-bc*aa,ab*bc-ca*bb};}
    double det(const Gram&j)const{return aa*j.aa+ab*j.ab+ca*j.ca;}
    double quad(Pt p)const{auto [a,b,c]=p;return a*a*aa+b*b*bb+c*c*cc+2*(a*b*ab+b*c*bc+c*a*ca);}
};
long long d_calls,steps;
bool badpair(const Shape &T,const Shape &R={},int alt=0,int nit=32){
    d_calls++;
    int m=T.n,n=m+R.n;
    Pt P[12],L[12];
    double w[12];
    for(int i=0;i<n;i++){P[i]=pt(i<m?T[i]:R[i-m]);if(i>=m&&alt)P[i]=P[i]*.5;w[i]=1./n;}
    for(int it=0;it<nit;it++){
       steps++;
       Gram g;
       double sum=0;
       for(int k=0;k<2;k++){
          int l=k?m:0,h=k?n:m;if(l==h)break;
          Pt b{};double s=0;
          for(int i=l;i<h;i++){b=b+P[i]*w[i];s+=w[i];}
          sum+=s;
          b=b*((alt&&k)?0:1./s);
          for(int i=l;i<h;i++){L[i]=P[i]-b;g.add(L[i],w[i]);}
       }
       auto j=g.adj();
       double q=g.det(j);
       if(q*27*W2>64.00001*sum*sum*sum){
          Matrix L{alt?1:2};
          for(int i=0;i<n;i++){
              int cost=i>=m&&alt?16:4;
              int v=weight(16384*w[i]/(sum*cost));
              L.put(0,i<m?1:alt?0:2,i<m?T[i]:R[i-m],v);
              L.cost+=cost*v;
          }
          return L.check();
       }
       if(q<1e-20)return false;
       double f=0;
       for(int i=0;i<n;i++){
          double a=j.quad(L[i])/(3*q)*sum;
          f=max(f,a);w[i]*=max(.02,a);
       }
       if(q*f*f*f*27*W2<63.99999*sum*sum*sum)return false;
    }
    return false;
}
vector<Shape> shapes[9];
void expand(Shape &V,const S &L){
    if(!badpair(U,V))shapes[typ(V)].push_back(V);
    else return;
    if(V.n==big)return;
    for(int i=0;i<int(L.size());i++){
       int v=L[i];if(!addable(V,v))continue;
       V[V.n++]=v;
       S K;
       if(V.n<big)for(int j=i+1;j<int(L.size());j++)if(ok(L[j]-v))K.push_back(L[j]);
       expand(V,K);
       V.n--;
    }
}
void gen(){
    U=big==4?Shape{0,X,Y,Z}:big==5?Shape{0,X,Y,X+Y,Z}:anchor==6?Shape{0,X,Y,Z,Z+X,Z+Y}:Shape{X+Y-Z,0,X,Y,X+Y,Z};
    assert(is_sorted(U.begin(),U.end())&&typ(U)==anchor);
    S L;
    for(int i=-2;i<=2;i++)for(int j=-2;j<=2;j++)for(int k=-2;k<=2;k++){
       V d=i+Y*j+Z*k;
       if(!par(d)||abs(i+j+k)>2)continue;
       bool a=true;
       for(int l=0;l<big;l++)for(int m=0;m<l;m++)for(int n=0;n<m;n++)
         if(abs(det(U[m]-U[l],U[n]-U[l],d))>2)a=false;
       if(a&&!badpair(U,Shape{d},{1})){good[d+MD]=1;if(d>0)L.push_back(d);}
    }
    sort(L.begin(),L.end());
    Shape v={0};expand(v,L);
    cout<<"U "<<U<<" D "<<L.size()<<" calls "<<d_calls<<" steps "<<steps<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
    for(int i=1;i<=8;i++)cout<<i<<":"<<shapes[i].size()<<" ";cout<<endl;
}
