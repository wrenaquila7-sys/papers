// Upper bound for integral of an absolute score. Integer clipping and convexity only.
#include <price.hpp>
#include <vol.hpp>
constexpr i64 one=i64(1)<<32;
static i64 up(big a,big b){
    assert(a>=0 && b>0);
    big v=(a+b-1)/b;
    assert(v<(big(1)<<46));
    return i64(v);
}
struct vertex{
    vec x;                    // lower bounds
    i64 last,q,w,l;           // upper bounds (last is the tail mass coordinate)
};
struct integrator{
    int K,m;                  // 0 for direct integral, else K for projection, m for triangle grid
    i64 cut;
    big limit;                // squared diameter target, no effect on correctness
    count_t pieces=0;
    big upper=0, lo=0, hi=0;
    void report(engine& e){
        printf("refined %llu upper %s\n",pieces,decimal(upper).c_str());
        e.report();
    }
    void price(vertex& v) const{
        v.w=one;
        for(auto x:v.x)v.w=up(big(v.w)*one,8*x);
        v.l=one;
        if(!K)return;
        i64 t=up(big(v.last)*unit-big(K-4)*cut*one,cut);
        assert(10*t<=22*one);
        if(K==8){
            // L4 <= t^3/36
            v.l=up(big(t)*t*t,big(36)*one*one);
            return;
        }
        // L3 <= t^2/(12*m^2) times sum over the m^2 small triangles of 3 corner values.
        i64 acc=0;
        for(int i=0;i<=m;i++)for(int j=0;i+j<=m;j++){
            int sides=(!i)+(!j)+(i+j==m);
            int c=sides==2?1:sides==1?3:6;
            acc+=c*up(big(t)*t*one,big(m*one+i*t)*(m*one+j*t));
        }
        v.l=up(acc,12);
    }
    i64 bound(array<vertex,k>& v,int depth){
        if(limit>0 && depth<50){
            int a=0,b=0;
            big longest=limit;
            for(int i=0;i<k;i++)for(int j=0;j<i;j++){
                big d=0;
                for(int m=0;m<k;m++){
                    big t=v[i].x[m]-v[j].x[m];
                    d+=t*t;
                }
                if(d>longest){a=i;b=j;longest=d;}
            }
            if(a!=b){
                vertex l=v[a],r=v[b],z;
                for(int i=0;i<k;i++)z.x[i]=(l.x[i]+r.x[i])/2;
                z.q=(l.q+r.q+1)/2;
                z.last=(l.last+r.last+1)/2;
                price(z);
                v[a]=z;i64 y=bound(v,depth+1);v[a]=l;
                v[b]=z;i64 w=bound(v,depth+1);v[b]=r;
                return (y+w+1)/2;
            }
        }
        pieces++;
        big q=0,w=0,l=0,qw=0,ql=0,wl=0,qwl=0;
        for(auto& u:v){
            q+=u.q;w+=u.w;l+=u.l;
            qw+=big(u.q)*u.w;
            if(K){
                ql+=big(u.q)*u.l;wl+=big(u.w)*u.l;
                qwl+=big(u.q)*u.w*u.l;
            }
        }
        if(!K)return up(q*w+qw,big(k)*(k+1)*one);
        return up(q*w*l+qw*l+ql*w+wl*q+2*qwl,big(k)*(k+1)*(k+2)*one*one);
    }
    void charge(const cell& p,int label,const form& f,engine& e){
        vector<vertex> vertices;
        for(auto& r:p){
            vertex v;
            big a=f.at(r),b=big(unit)*r.den*(K?1260:1);
            assert(0<=a && a<=512*b);
            v.q=up(a*one,b);
            for(int i=0;i<k;i++)v.x[i]=big(r.v[i])*one/r.den;
            v.last=up(big(r.v[k-1])*one,r.den);
            price(v);
            vertices.push_back(v);
        }
        auto add=[&](const simplex& t){
            e.ntri++;
            factor measure=volume(t);
            lo+=measure.lo;
            hi+=measure.hi;
            big vol=measure.hi;
            if(!vol || f.u==vec{})return;
            array<vertex,k> v;
            for(int i=0;i<k;i++)v[i]=vertices[t[i]-p.data()];
            upper+=vol*bound(v,0);
        };
        triangulate(p,label,add);
    }
    void operator()(const cell& p,int label,const form& f,engine& e){
        if(e.leaves%200000==0)report(e);
        if(int z=signcell(p,f))charge(p,label,f*z,e);
        else{
            auto cut=halves(p,f,label);
            e.ncross++;
            charge(cut.first,label+1,f,e);
            charge(cut.second,label+1,f*(-1),e);
        }
    }
};
int main(int argc,char**argv){
    assert(argc==5);
    int K=atoi(argv[2]),m=atoi(argv[3]),size=atoi(argv[4]);
    assert((!K||K==7||K==8) && 1<=m && m<=20 && 0<=size && size<10000);
    engine e(atol(argv[1]),K);
    assert(big(e.cut)*91>=10*unit); // t<=2.1 for K=7
    big b=big(size)*one/10000;
    integrator st{K,m,e.cut,b*b};
    e.info();
    printf("size %d grid %d\n",size,m);
    e.partition(e.initial,k,st);
    st.report(e);
    printf("VOL %d %d %s %s\n",k,K,decimal(st.lo).c_str(),decimal(st.hi).c_str());
    printf("UP %d %d %s * %d / (2^100 * %d)\n", k,K,decimal(st.upper).c_str(),
        1<<(3*k),factorial(k-1));
}
