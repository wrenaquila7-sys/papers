// Interval proof for the orders 5, 7, 11, 13. Only the rational coefficient data
// are shared with the scaled test. Use the original planar vectors throughout.
#include "arithmetic.h"
#include <fstream>
#include <string>
#include <vector>
#include <ctime>

using std::string;
int n,sg;
B pi,q,inrad,circ,halfside,M;
V A,P,Q,nu,nv;
struct Pair {int m,l; B C,S;};
struct Series {
    std::vector<Pair> v;
    void add(char code,int j,int k,B t){
        int m=j+k,l=j-k;
        CHECK((m==1||m==3||m==5)&&(l==1||l==3||l==5));
        Pair item{m,l,0,0};
        if(code=='L'){
            CHECK(k==0); item.S=t/(2*n*j);
        }else if(code=='c')item.C=t*root(3)*square(q);
        else {CHECK(code=='s'); item.S=-sg*t*root(3)*square(q);}
        for(auto& f:v)if(f.m==m&&f.l==l){f.C=f.C+item.C; f.S=f.S+item.S;return;}
        v.push_back(item);
    }
};
Series terms,pivot[2];
void readCoefficients(const string& path){
    std::ifstream file(path); CHECK(file);
    int cnt=0,j,k,d; char tag,c;
    while(file>>tag>>j>>k>>d){
        if(d==-1){CHECK(cnt<2);pivot[cnt++].add(tag,j,k,1); continue;}
        CHECK(d>=0&&d<8);
        B t[8]; long h,b;
        for(int i=0;i<=d;++i){CHECK(file>>h>>c>>b); CHECK(abs(h)<2000000&&c=='/'&&b==1000000); t[i]=B(h)/b;}
        B coef=t[d]; while(d>0)coef=q*coef+t[--d];
        terms.add(tag,j,k,coef);
    }
    CHECK(cnt==2&&file.eof());
}
struct Harmonics {
    V h[6];
    Harmonics(V z,double radius){
        V a=power(z,n),b=times(a,a),w=a;
        for(int i=1;i<=5;i+=2){
            if(i>1)w=times(w,b);
            double e=inc(radius*(n*i));
            if(e>=2){h[i]={ball(1),ball(1)};continue;}
            // Linear and quadratic Taylor bounds, also both coordinates 1-Lipschitz.
            auto range=[&](B f,B g){
                double r=min(e,inc(e*inc(g.norm()+0.5*e)));
                return (f+ball(r)).clip(ball(1));};
            h[i]={range(w.x,w.y),range(w.y,w.x)};
        }
    }
};
V elevation(double l){
    B x=(B(l)*0.5);
    x={std::clamp(x.l,0.,1.),std::clamp(x.r,0.,1.)};
    return {root(1-square(x)),x};
}
// Cover both the original arc and any interpolation to pi/2 in the
// last 2^-20 below the diameter. Do not differentiate in that strip.
const double smoothFrom=2-0x1p-20;
struct Eval {
    B f;
    bool smooth=false;
    V grad;
    V R,T;
    B rr,rt,tt;
    B hess(V a,V b)const{
        CHECK(smooth);
        B ar=inner(a,R),at=inner(a,T),br=inner(b,R),bt=inner(b,T);
        return rr*ar*br+rt*(ar*bt+at*br)+tt*at*bt;
    }
};
// order = 0 range, 1 also gradient where available, 2 also Hessian.
template<int order> Eval eval(V e,const Series& coeff=terms){
    Eval out;
    B L=length(e);
    CHECK(L.l>0);
    V center=unit(e.center());
    B proj=inner(center,e);
    double ang=4;
    if(proj.l>0)ang=inc(wedge(center,e).norm()/proj.l);
    V za=elevation(L.l),zb=elevation(L.r>=smoothFrom?2:L.r),zc=unit(za+zb);
    auto dh=[&](V x){B p=inner(zc,x);CHECK(p.l>0);return inc(wedge(zc,x).norm()/p.l);};
    Harmonics D(-center.turn(),ang),Z(zc,max(dh(za),dh(zb)));
    B fd,fz,fdd,fdz,fzz;
    for(auto& item:coeff.v){
        int m=n*item.m,l=n*item.l;
        V a=D.h[item.m],b=Z.h[item.l];
        B W=item.C*b.x+item.S*b.y;
        B part=a.x*W; out.f=out.f+part;
        if constexpr(order>=1){
            B Wz=l*(item.S*b.x-item.C*b.y);
            fd=fd-m*a.y*W; fz=fz+a.x*Wz;
            if constexpr(order>=2){
                fdd=fdd-(m*m)*part; fzz=fzz-(l*l)*part; fdz=fdz-m*a.y*Wz;
            }
        }
    }
    if constexpr(order>=1){
        if(L.l<=2&&L.r>=smoothFrom)return out;
        B one=recip(L),u=L.l>2?B(0):recip(root(4-square(L)));
        out.smooth=true;
        out.R=e*one;out.T=out.R.turn();
        out.grad=out.T*(one*fd)+out.R*(u*fz);
        if constexpr(order==2){
            out.rr=square(u)*(fzz+L*u*fz);
            out.rt=one*(u*fdz-one*fd);
            out.tt=one*(one*fdd+u*fz);
        }
    }
    return out;
}
struct Mat {
    B x,y,u,v,w;
    B det()const{return u*w-square(v);}
};
// Shape given by (e=B-A, f=C-A). Derivatives in directions (d,0),(0,k).
Mat deriv(V e,V f,V d,V k,const Series& coeff,bool area=true){
    Eval a=eval<2>(e,coeff),b=eval<2>(f-e,coeff),c=eval<2>(-f,coeff);
    CHECK(a.smooth&&b.smooth&&c.smooth);
    B factor=area?.5:0;
    return {inner(a.grad-b.grad,d)+factor*wedge(d,f),
            inner(b.grad-c.grad,k)+factor*wedge(e,k),
            a.hess(d,d)+b.hess(d,d),factor*wedge(d,k)-b.hess(d,k),
            b.hess(k,k)+c.hess(k,k)};
}
double amplitude;
void setup(const string& filename){
    CHECK(n==5||n==7||n==11||n==13);
    sg=n%3==1?1:-1; pi=piBound(); q=sg*pi/n;
    inrad=polar(q*.5).x; circ=inrad/polar(q).x; halfside=circ*(sg*polar(q).y);
    A={circ,0};
    B w=(pi-q)/3,axis=2*w+q*.5,N=inrad+circ*polar(w).x;
    V axisvec=polar(axis);
    B v=N/(2*axisvec.y),H=(N-v*polar(q*.5).y)/inrad;
    P=times(axisvec,{H,v}); Q=axisvec.turn()*(2*v); // edges from A
    nu=polar(2*w+q); nv=polar(4*w+q);
    CHECK(inner(A+P,nu.turn()).norm()<halfside.l&&inner(A+Q,nv.turn()).norm()<halfside.l);
    M=v*H;
    printf("n=%d\n",n);
    show("M",M); show("density",n*inrad*halfside/(2*M));
    readCoefficients(filename);
    V d=nu.turn(),k=nv.turn();
    Mat base=deriv(P,Q,d,k,terms);
    Mat l=deriv(P,Q,d,k,pivot[0],false),r=deriv(P,Q,d,k,pivot[1],false);
    B det=l.x*r.y-r.x*l.y;
    B delta[]={(r.x*base.y-r.y*base.x)/det,(l.y*base.x-l.x*base.y)/det};
    show("uncorrected x",base.x); show("uncorrected y",base.y); show("pivot determinant",det);
    CHECK(base.x.l>0||base.x.r<0);
    for(int i=0;i<2;++i){
        show("delta",delta[i]);CHECK(delta[i].norm()<1e-5);
        for(auto& p:pivot[i].v){bool found=false;for(auto& s:terms.v)if(s.m==p.m&&s.l==p.l){
            s.C=s.C+p.C*delta[i];s.S=s.S+p.S*delta[i]; found=true;
        } CHECK(found);}
    }
    Mat test=deriv(P,Q,d,k,terms);
    for(auto z:{P,Q,P-Q}){CHECK(length(z).r<1.9&&length(z).l>1.5);}
    // A true failure of zero potential. Use the vertices nearest equal gaps.
    int gap=(n+1)/3;
    V q1=polar(2*gap*pi/n)*circ-A,q2=polar(4*gap*pi/n)*circ-A;
    B zero=.5*wedge(q1,q2)-M;
    show("zero potential excess",zero); CHECK(zero.l>0);
    // Angular harmonic 1 at zero and its derivative in h at pi/2.
    B origin,diam;
    for(auto& z:terms.v)if(z.m==1){
        origin=origin+z.C;
        diam=diam-((n*z.l)%4==1?1:-1)*n*z.l*z.C;
    }
    show("m=1 at zero",origin); show("m=1 h derivative at diameter",diam);
    CHECK(origin.r<0||origin.l>0); CHECK(diam.r<0||diam.l>0);
    CHECK(test.x.l<=0&&test.x.r>=0&&test.y.l<=0&&test.y.r>=0);
    show("tangential det",test.det());
    B S; for(auto& p:terms.v)S=S+root(square(p.C)+square(p.S)); amplitude=S.r;
    CHECK((3*B(amplitude)+circ*.25).r<M.l);
    printf("  crude |phi| <= %.12g\n",amplitude);
}
// Fixed neighbourhood in the two normal offsets and the two tangent offsets.
// At A the cone of inward displacements is spanned by (-sin(a),+-cos(a)).
double normalSize,tangentSize;
long cells; int maxlevel;
struct Region{B b[4];};
bool localCell(Region reg,bool tang,int depth=0){
    cells++;maxlevel=max(maxlevel,depth);
    V e=P+nu*reg.b[0]+nu.turn()*reg.b[2],f=Q+nv*reg.b[1]+nv.turn()*reg.b[3];
    if(tang){
        Mat m=deriv(e,f,nu.turn(),nv.turn(),terms);
        if(m.u.r<0&&m.det().l>0)return true;
    }else{
        Mat m=deriv(e,f,nu,nv,terms);
        V a=polar(q);
        if(m.x.l>0&&m.y.l>0){
            V g=nu*m.x+nv*m.y;
            if((-sg*a.y*g.x).l>(a.x*g.y).norm())return true;
        }
    }
    if(depth>=(tang?12:17))return false;
    double lengthmax=0; int k=-1;
    for(int i=0;i<4;i++)if(reg.b[i].r-reg.b[i].l>lengthmax){k=i;lengthmax=reg.b[i].r-reg.b[i].l;}
    CHECK(k>=0);
    Region left=reg,right=reg;
    left.b[k].r=right.b[k].l=reg.b[k].mid();
    return localCell(left,tang,depth+1)&&localCell(right,tang,depth+1);
}
void localProof(){
    Mat m=deriv(P,Q,nu,nv,terms);
    V g=nu*m.x+nv*m.y;V a=polar(q);
    show("corner inward 1", -sg*a.y*g.x+a.x*g.y);
    show("corner inward 2", -sg*a.y*g.x-a.x*g.y);
    for(int j=0;j<12;j++){
        normalSize=0.001/(1<<j);tangentSize=0.005/(1<<j);
        B t=ball(tangentSize),s=ball(normalSize);
        cells=0;maxlevel=0;
        bool ok=localCell({{0,0,t,t}},true)&&localCell({{s,s,t,t}},false);
        printf("  local normal=%.9g tangent=%.9g cells=%ld maxdepth=%d ok=%d\n",normalSize,tangentSize,cells,maxlevel,ok);
        if(ok)return;
    }
    CHECK(false);
}
void globalProof();
int main(int argc,char**argv){
    setvbuf(stdout,nullptr,_IOLBF,0);
    CHECK(argc==3||argc==4);
    CHECK(std::fegetround()==FE_TONEAREST&&inc(0)*2>0&&dec(0)*2<0);
    n=atoi(argv[1]);setup(argv[2]);localProof();
    if(argc==3)globalProof();
    return 0;
}
// Place two vertices on sides 0 and j, the last vertex in fan triangle k.
// Each side has centre a*n and half vector s*turn(n).
struct Domain {V base[3],step[4];};
struct Contact {V e,f,u,v;};
std::vector<Contact> stars;
bool nearby(const array<V,3>& sides){
    for(int h=0;h<3;h++)for(auto& c:stars){
        V e=sides[h];
        if(abs(e.x.mid()-c.e.x.mid())>0.03||abs(e.y.mid()-c.e.y.mid())>0.03)continue;
        e=e-c.e;V f=-sides[(h+2)%3]-c.f;
        if(inner(c.u,e).norm()<=normalSize&&wedge(c.u,e).norm()<=tangentSize&&
           inner(c.v,f).norm()<=normalSize&&wedge(c.v,f).norm()<=tangentSize)return true;
    }
    return false;
}
long nodes=0,emptyboxes=0,cheap=0,plain=0,mvt=0,local=0;
int high=0;
double worst=-100;
void dfs(const Domain& d,Region b,int depth){
    nodes++;high=max(high,depth);
    if(nodes%2000000==0)printf("  visiting %ld, maxdepth %d, %.2fs\n",nodes,high,clock()/double(CLOCKS_PER_SEC));
    // discard or tighten the fan triangle t,u domain |t|+u<=1
    auto& t=b.b[2];auto& u=b.b[3];
    double cap=inc(1-u.l);
    if(t.l>cap||t.r< -cap){emptyboxes++;return;}
    t=t.clip(ball(cap));
    u.r=min(u.r,inc(1-max({0.,t.l,-t.r})));
    if(u.r<u.l){emptyboxes++;return;}
    V p[3]={d.base[0],d.base[1],d.base[2]},r[3]{};
    B offset[4];double weight[4];int var[]={0,1,2,2};
    for(int i=0;i<4;i++){
        double center=b.b[i].mid(); offset[i]=b.b[i]-center;
        p[var[i]]=p[var[i]]+d.step[i]*center;
        r[var[i]]=r[var[i]]+d.step[i]*offset[i];
        weight[i]=offset[i].norm()*(i==3?inrad.r:halfside.r);
    }
    V ab=p[1]-p[0],ac=p[2]-p[0];
    B area0=wedge(ab,ac)*.5;
    B area=area0;
    for(int i=0;i<3;i++){
        area=area+.5*wedge(r[i],p[(i+1)%3]-p[(i+2)%3]+r[(i+1)%3]);
    }
    if((area+3*B(amplitude)).r<M.l){cheap++;return;}
    array<V,3> mid{ab,p[2]-p[1],-ac},sides;
    bool small=true;
    for(int i=0;i<3;i++){
        sides[i]=mid[i]+(r[(i+1)%3]-r[i]);
        if(length(sides[i]).l<=0.00001)small=false;
    }
    if(small){
        Eval e[3];B obj=area;bool diff=true;
        for(int i=0;i<3;i++){
            e[i]=eval<1>(sides[i]);diff=diff&&e[i].smooth;
            obj=obj+e[i].f.clip(ball(amplitude));
            B z=obj+(2-i)*B(amplitude);
            if(z.r<M.l){worst=max(worst,inc(z.r-M.l));plain++;return;}
        }
        if(diff){
            B center=area0;
            for(int i=0;i<3;i++)center=center+eval<0>(mid[i]).f;
            double scores[4];
            for(int i=0;i<4;i++){
                int v=var[i],next=(v+1)%3,prev=(v+2)%3;
                // dA=0.5 dp_i cross (p_next - p_prev)
                B slope=inner(e[prev].grad-e[v].grad,d.step[i])-.5*wedge(d.step[i],sides[next]);
                B spread=offset[i]*slope; center=center+spread;
                scores[i]=spread.norm();
            }
            if(center.r<M.l){worst=max(worst,inc(center.r-M.l));mvt++;return;}
            if(nearby(sides)){local++;return;}
            for(int i=0;i<4;i++)weight[i]=scores[i]+.005*weight[i];
        }
    }
    int sel=std::max_element(weight,weight+4)-weight;
    B range=b.b[sel];double cut=range.mid();
    if(depth>125||cut<=range.l||cut>=range.r){
        fprintf(stderr,"Unresolved at depth %d\n",depth);
        for(auto v:b.b)show("variable",v);
        for(auto v:sides){show("ex",v.x);show("ey",v.y);}
        CHECK(false);
    }
    Region right=b;
    b.b[sel].r=right.b[sel].l=cut;
    dfs(d,b,depth+1); dfs(d,right,depth+1);
}
void globalProof(){
    for(int i=0;i<n;i++){
        B alpha=pi*(2*i)/n;
        V z=polar(alpha);
        stars.push_back({times(z,P),times(z,Q),times(z,nu),times(z,nv)});
        stars.push_back({times(z,mirror(Q)),times(z,mirror(P)),times(z,mirror(nv)),times(z,mirror(nu))});
    }
    int count=0;
    for(int j=1;j<n;j++){
        for(int k=0;k<n;k++){
            V a=polar(pi/n),b=polar(pi*(2*j+1)/n),c=polar(pi*(2*k+1)/n);
            Domain d{{a*inrad,b*inrad,c*inrad},{a.turn()*halfside,b.turn()*halfside,c.turn()*halfside,-c*inrad}};
            dfs(d,{{ball(1),ball(1),ball(1),B(0,1)}},0);
            count++;
        }
        printf("  second side %d finished. nodes=%ld local=%ld cpu=%.2fs\n",j,nodes,local,clock()/double(CLOCKS_PER_SEC));
    }
    long leaves=emptyboxes+cheap+plain+mvt+local;
    CHECK(2*leaves==nodes+count&&local>0&&worst<0);
    printf("PASS n=%d roots=%d nodes=%ld maxdepth=%d empty=%ld crude=%ld range=%ld gradient=%ld local=%ld range_or_gradient_worst=%.12e cpu=%.2fs\n",n,count,nodes,high,emptyboxes,cheap,plain,mvt,local,worst,clock()/double(CLOCKS_PER_SEC));
}
