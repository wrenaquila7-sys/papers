// Alternative exhaustive check for the seven-colour consecutive-row case.
// Test all subsets on seven labelled blocks. No identification by rotation.
// Modules use signed lengths in units of 10^-5. Linear forms scaled by six.
#include <array>
#include <algorithm>
#include <cmath>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <bit>
using namespace std;
using Vec=array<int,14>;
constexpr int unit=100000,N=1<<21;
using num=long long;
using wide=__int128;
constexpr int pop(unsigned n){return popcount(n);}
struct Rule{Vec v;int upper;};
struct Range {int step,ext,middle;};
int signs=5400,rad,ms;
long long certs,passes,leaves;
vector<Range> plan;
int down(double a){return int(floor(a));}
int upRoot(num a){
    int r=sqrt(double(max(a,0LL)))+1; assert(r>0&&num(r)*r>a);return r;
}
int adj[21];
// Alternative step index, relative to block start.
int row(int a){return (4-a%3)%3;}   // 0 -> 1, 1 -> 0, 2 -> 2
int id(int i,int d,int far){return (i%7)*4+2*(d-1)+far;}
int occupied[21],diags[21][2];
Vec coordinate(int i){
    Vec v{};for(int j=0;j<7;j++)v[j]=2;
    v[(i+1)%7]-=6;v[(i+4)%7]-=6;return v;
}
void init(){
    // Represent a class by the four positions along a periodic row walk.
    // Shifting one basic step by -p changes exactly the suffix after it.
    for(int a=0;a<21;a++){
        const int start=a/3,k=row(a);
        int mask=0;
        for(int l=0;l<4;l++)for(int r=l+1;r<4;r++)if(r-l<3){
            int far=(l<=k&&k<r)^(r-l==2);
            int e=1<<id(start+l,r-l,far);
            mask|=e;
            if(l==1&&r==2)diags[a][1]|=e;
            if(r-l==2)diags[a][0]|=e;
        }
        assert(pop(mask)==5&&pop(diags[a][0])==2&&pop(diags[a][1])==1);
        occupied[a]=mask;
        for(int b=0;b<a;b++){
            int shared=0;
            for(int gauge=-1;gauge<=1;gauge++){
                int n=0;
                for(int x=0;x<4;x++)for(int y=0;y<4;y++)
                    n+=((a/3+x-b/3-y)%7==0 && (x>k)-(y>row(b))==gauge);
                shared=max(shared,n);
            }
            if(shared==3){adj[a]|=1<<b;adj[b]|=1<<a;}
        }
    }
}
bool connected(int m){
    int r=m&-m;
    for(int old=0;r!=old;){
        old=r;
        for(int t=r;t;t&=t-1)r|=m&adj[countr_zero(unsigned(t))];
    }
    return r==m;
}
// Seek an integral contradiction by nonnegative coordinate descent.
// All decision arithmetic below is evaluated separately on integer rows.
bool excluded(const vector<Rule>&a){
    assert(a.size()<=110);
    double dual[112]={},n[112]={},x[14]={};
    for(unsigned j=0;j<a.size();j++){
        for(auto c:a[j].v){assert(abs(c)<=12);n[j]+=c*c;}
        assert(n[j]>0&&abs(a[j].upper)<2000000);
    }
    for(int round=0;round<220;round++){
        for(int k=int(a.size())-1;k>=0;k--){
            double v=-a[k].upper;
            for(int i=0;i<14;i++)v+=a[k].v[i]*x[i];
            double d=max(v/n[k],-dual[k]);dual[k]+=d;
            for(int i=0;i<14;i++)x[i]-=d*a[k].v[i];
        }
        if(round!=0 && round!=3&&round!=7&&round!=25&&round!=75&&round!=219)continue;
        num rhs=0;array<num,14> z{};
        for(unsigned j=0;j<a.size();j++)if(dual[j]>0){
            num f=llround(min(1e7,40*dual[j]));assert(f>=0&&f<=10000000);
            rhs+=f*a[j].upper;
            for(int k=0;k<14;k++)z[k]+=f*a[j].v[k];
        }
        wide norm=0;for(auto v:z)norm+=wide(v)*v;
        if(rhs<0&&wide(rhs)*rhs>wide(ms)*unit*unit/1000*norm){certs++;return true;}
        if(round==7){
            double len=0;for(double y:x)len+=y*y;
            if(len<.90*ms*unit*unit/1000)return false;
        }
    }
    return false;
}
void outer(vector<Rule>&a,int c,Range h){
    int i=c/3;
    for(int k:{0,2}){
        auto u=coordinate(i+k);u[i]-=3;
        if(k==row(c))for(int &v:u)v=-v;
        u[7+i]=-3;a.push_back({u,6*rad-(k==row(c)?4:2)*h.step});
    }
}
void primary(vector<Rule>&a,int c,Range h){
    int i=c/3,k=row(c);
    if(k==1)return;
    auto u=coordinate(i+2-k);u[i]-=2;a.push_back({u,6*signs-2*h.step});
}
void wall(vector<Rule>&a,int e,Range h){
    int i=e/4,offset=e%4;
    auto t=coordinate(i+(offset>=2?2:0));
    if(offset>=2)t[i]-=6;
    if(offset%2)for(auto &v:t)v=-v;
    a.push_back({t,6*(offset<2?h.ext:h.middle)-(offset%2?4:2)*h.step});
}
// Enumerate the seven primaries globally. For absent blocks allow every
// class with no shared face or changed middle edge in this component.
bool assign(int m,Range h,int i,vector<Rule>&a,int walls,int used){
    if(i==7){
        auto full=a;
        for(int t=walls;t;t&=t-1)wall(full,countr_zero(unsigned(t)),h);
        leaves++;return excluded(full);
    }
    bool inside=(m>>(3*i)&7);
    int fixed=int(a.size());
    for(int b=3*i;b<3*i+3;b++){
        if(inside&&!(m>>b&1))continue;
        int left=walls;
        if(!inside){
            if((m&adj[b])||(used&diags[b][1]))continue;
            outer(a,b,h);
        }else for(int c=3*i;c<3*i+3;c++)if(m>>c&1)left&=~diags[c][c==b];
        primary(a,b,h);
        if(!excluded(a)&&!assign(m,h,i+1,a,left,used))return false;
        a.resize(fixed);
    }
    return true;
}
int main(int argc,char**argv){
    assert(argc>=4);
    init();int area=atoi(argv[1]),g=atoi(argv[2]);ms=atoi(argv[3]);
    signs=argc==5?atoi(argv[4]):5400;
    rad=upRoot(num(unit)*unit-num(200*g-unit)*(200*g-unit));
    for(int lo=1270;lo<1888;){
        int hi=min(lo+20,1888);
        int r=unit+upRoot(num(unit)*unit-num(50*lo)*(50*lo));
        auto bound=[&](int k){return upRoot(num(r)*r-num(k*100*g)*(k*100*g));};
        plan.push_back({area*unit/hi,bound(1),bound(2)});
        lo=hi;
    }
    int hcut=g==605?1690:1550;
    Range low{area*unit/hcut,0,0};
    int count[22]={},open[22]={},nd=0,connected_total=0;
    vector<char> skip(N);
    for(int m=1;m<N;m++){
        int d=pop(m);
        if(d<5||d==6)continue;
        if(d>=8)for(int t=m;t;t&=t-1)if(skip[m-(t&-t)]){skip[m]=true;break;}
        if(skip[m]||!connected(m))continue;
        connected_total++;
        count[d]++;
        vector<Rule> a;int used=0;
        for(int t=m;t;t&=t-1){
            int c=countr_zero(unsigned(t));used|=occupied[c];
            outer(a,c,d==5?low:plan.back());
        }
        if(excluded(a)){if(d>5)skip[m]=true;continue;}
        open[d]++;
        if(d==5){
            for(int j=0;j<7;j++){
                Vec v{};v[j+7]=-1;a.push_back({v,-63500});
                if(!excluded(a)){printf("Unsettled double %d %d\n",m,j);return 1;}
                a.pop_back();nd++;
            }
        }else for(auto h:plan){
            vector<Rule> row;
            for(int t=m;t;t&=t-1)outer(row,countr_zero(unsigned(t)),h);
            if(!excluded(row)&&!assign(m,h,0,row,used,used)){
                printf("Unsettled component %d %d\n",m,h.step);return 1;
            }
        }
    }
    for(int i=5;i<=21;i++)if(count[i])printf("size %d tested %d open %d\n",i,count[i],open[i]);
    printf("PASS %d %d %d connected %d double %d leaves %lld proofs %lld\n",area,g,ms,connected_total,nd,leaves,certs);
}
