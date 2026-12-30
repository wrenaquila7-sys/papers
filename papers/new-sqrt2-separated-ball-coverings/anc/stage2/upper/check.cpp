// High axes. Unlike flat/proof.cpp we use a sixth variable for the axis
// and transverse radii and signed heights for the two vertices.
#define MIXDIM 6
#include "../even/prices.h"
using namespace mix;
using Cell=array<I,D>;
int degree,slope,mode,allowance,small;
int sides[14]; // number of endpoints whose two bits are zero
Z target[14];
int rep[14];
Z lower(const J& t){
    Z v=t.lo();
    for(int i=0;i<D;i++)v+=max(Z(0),t.c[quad(i,i)]);
    return v;
}
Z gapLow(Z a){
    assert(7*K/8<=a&&a<=K);
    I rho=rt(pt(K)-pt(a)*pt(a));
    I u=rt(pt(K/2)),A=u+rho;
    I Q=rt(pt(K)-divpos(pt(K/2),pt(a)*pt(a)));
    return 2*anglePt(A.h,Q.l).l;
}
bool dual(J f,const array<J,6>& cons,Z goal){
    // All g in cons are <=0 at feasible points. Increasing any
    // multiplier preserves the lower-bound direction.
    Z bound=lower(f);
    for(int pass=0;pass<4;pass++){
        int j=-1;
        J best;
        for(int i=0;i<6;i++){
            const J& g=cons[i];
            if(g.hi()<=0)continue;
            for(int l=1;l<=D;l++){
                Z a=f.c[l],b=g.c[l];
                if(!a||!b||(a>0)==(b>0)||abs(a)>32*abs(b))continue;
                Z m=flo(4096*W(abs(a)),abs(b));
                J s=f+pt(m*(K/4096))*g;
                Z t=lower(s);
                if(t>goal)return true;
                if(t>bound){best=s;bound=t;j=i;}
            }
        }
        if(j<0)break;
        f=best;
    }
    return false;
}
struct Spoke{
    J r,z,x,y,k;
    bool ok=false;
    Spoke(const J& a,const J& a2,const J& R,const J& Z0):r(R),z(Z0){
        x=sq(r)+sq(z+a);y=sq(r)+sq(z-a);
        auto bad=[](const J& t){return t.hi()<2*K||t.lo()>4*K;};
        if(bad(x)||bad(y))return;
        k=pt(K/2)*(sq(r)+sq(z)-a2);
        if(lower(sq(k)-(J(K)-a2)*sq(r))>0)return;
        ok=true;
    }
};
long long visits,scored,asks,retry;
int depth;
double nextCheck=10;
double elapsed(){return double(clock())/CLOCKS_PER_SEC;}
void report(){
    printf("visits %lld scored %lld prices %lld retries %lld depth %d sec %.2f\n",visits,scored,asks,retry,depth,elapsed());
    fflush(stdout);
}
unsigned remaining(const Cell& b,unsigned bits){
    Z span=((b[2]-b[4]).norm()+1)/2;
    I sqD=pt(K/2)-pt(span)*pt(span);
    if(sqD.l>0){
        I A=rt(pt(K/2))+rt(pt(K)-pt(b[5].l)*pt(b[5].l));
        if(2*anglePt(A.h,rt(sqD).l).l>b[0].h)return 0;
    }
    J a=box(5,b[5]),a2=sq(a);
    Spoke B(a,a2,box(1,b[1]),box(2,b[2]));
    if(!B.ok)return 0;
    Spoke C(a,a2,box(3,b[3]),box(4,b[4]));
    if(!C.ok)return 0;
    const auto &r=B.r,&s=C.r,&z=B.z,&w=C.z;
    J gap=box(0,b[0]);
    auto [u,c]=sincosJ(gap);
    J rs=r*s,cs=2*(c*rs),r2=sq(r),s2=sq(s);
    J R=r2+s2-cs,Q=R+sq(z-w);
    if(Q.hi()<2*K||lower(Q)>4*K)return 0;
    J circ=sq(B.k)*s2+sq(C.k)*r2-cs*(B.k*C.k)-(J(K)-a2)*sq(rs*u);
    if(lower(circ)>0)return 0;
    if(Q.lo()<=0||B.x.lo()<=0||B.y.lo()<=0||C.x.lo()<=0||C.y.lo()<=0)throw 1;
    Wedge E;
    J *t=E.t,*T=E.T;
    I d=pt(3*K/8);
    T[0]=pt(3*K/2)*a2;T[1]=d*Q;T[2]=d*B.x;T[3]=d*C.y;T[4]=d*C.x;T[5]=d*B.y;
    t[0]=gap;
    J v=rs*u,vol=a*v;
    J P=sq(v)-a2*R+r2*sq(w)+s2*sq(z)-cs*(z*w);
    t[1]=angleJ(P,2*(vol*sqrtJ(Q)));
    J F=a*(r-c*s),G=r*w-c*(s*z),H=a*(s-c*r),I0=s*z-c*(r*w);
    t[2]=angleJ(F+G,u*(s*sqrtJ(B.x)));t[5]=angleJ(F-G,u*(s*sqrtJ(B.y)));
    t[4]=angleJ(H+I0,u*(r*sqrtJ(C.x)));t[3]=angleJ(H-I0,u*(r*sqrtJ(C.y)));
    E.y=om*(gap+t[1]+t[2]+t[3]+t[4]+t[5]-J(fracpi(2,1))-pt(K/2)*db*vol);
    if(bits&~4096u)E.features();
    J deviation=t[0]-J(fracpi(2,degree));
    // Difference of a zero-sum comparison price and L_k.
    I multiplier;
    if(degree==4){
        assert(T[0].lo()>=rup(13,10));
        multiplier=frac(slope+43,100);
    }else{
        multiplier=frac(slope-80,100);
    }
    J ref=multiplier*deviation;
    J two(2*K);
    array<J,6> cons={circ,two-Q,two-B.x,two-B.y,two-C.x,two-C.y};
    scored++;
    unsigned todo=0;
    for(unsigned m=bits;m;m&=m-1){
        int row=countr_zero(m);
        asks++;
        if(row==12){
            // Inactive. Any of G4, G6, G7 is eligible. Use each candidate
            // in two different lower bounds and take the best bound.
            J H=frac(slope,100)*deviation;
            Z y;
            if(degree==4){
                if(lower(H)>=0)continue;
                y=lower(6*H+E.y);
            }else{
                auto h=E.choices(0);
                if(max({lower(H-h[0]),lower(H-h[1]),lower(H-h[2])})>=0)continue;
                y=max({lower(6*H+E.y-5*h[0]),lower(6*H+E.y-5*h[1]),lower(6*H+E.y-5*h[2])});
            }
            for(int i=1;i<=5;i++){
                auto c=E.choices(i);
                y+=min({lower(c[0]),lower(c[1]),lower(c[2]),lower(c[3])});
            }
            if(y<0)todo|=1u<<row;
            continue;
        }
        J price=ref-E.dot(0,marks[rep[row]],degree==4?2:1);
        if(lower(price)<=target[row]){
            if(!dual(price,cons,target[row]))todo|=1u<<row;
        }
    }
    return todo;
}
bool solve(Cell b,unsigned bits,int level=0){
    visits++;depth=max(depth,level);
    if((visits&65535)==0&&elapsed()>nextCheck){report();nextCheck=elapsed()+20;}
    Z floor=gapLow(b[5].l);
    b[0].l=max(b[0].l,floor);b[0].h=min(b[0].h,2*(PI+1)-(degree-1)*floor);
    if(b[0].l>b[0].h)return true;
    int weights[6]={2,5,3,5,3,6},j=0;
    auto width=[&](int i){return (b[i].h-b[i].l)*weights[i];};
    for(int i=1;i<D;i++)if(width(i)>width(j))j=i;
    if(width(j)<=K/2){
        try{bits=remaining(b,bits);}
        catch(int){retry++;}
        if(!bits)return true;
    }
    if(level>=90){
        printf("unresolved row %d",countr_zero(bits));
        for(auto x:b)printf(" [%.10f,%.10f]",x.l/double(K),x.h/double(K));
        puts("");return false;
    }
    Z m=(b[j].l+b[j].h)/2;
    assert(b[j].l<m&&m<b[j].h);
    Cell z=b;b[j].h=m;z[j].l=m;
    return solve(b,bits,level+1)&&solve(z,bits,level+1);
}
int main(int argc,char**argv){
    startup();
    assert(argc==4||argc==6||argc==7);
    degree=atoi(argv[1]);
    slope=atoi(argv[3]);
    if(argc>=6){
        mode=atoi(argv[4]);allowance=atoi(argv[5]);
        assert(degree==4&&mode>=1&&mode<=4&&allowance>=0&&allowance<1000000);
        small=argc==7?atoi(argv[6]):allowance;
        assert(small>=0&&small<=allowance);
        if(mode==1)assert(!allowance&&!small);
    }
    int n=atoi(argv[2]);
    unsigned bits=0;
    for(int m=0;m<=62;m+=2){
        int j=marks[m].row[0];
        // Mask zero uses link sentinel 16 in the graph. Here both sides are 00.
        int n0=m==0 ? 2 : (marks[m].link/4==0)+(marks[m].link%4==0);
        if(bits>>j&1)assert(sides[j]==n0);
        sides[j]=n0;rep[j]=m;bits|=1u<<j;
    }
    assert(bits==16383&&marks[0].row[0]==12&&rep[12]==0);
    int f=mode==4?2:1;
    int weight[7]={-f*allowance,-f*small,allowance,-f*small,-f*small,small,0};
    if(mode>=2){
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++){
            bool doubleZero=(i==0||k==0);
            if(mode==4&&!doubleZero)continue;
            if(mode==3&&doubleZero)continue;
            auto w=[&](int a,int b){return weight[mix::type[3-a][3-b]];};
            assert(w(0,i)+w(i,j)+w(j,k)+w(k,0)>=0);
        }
    }
    for(int j=0;j<14;j++){
        if(mode==1&&sides[j])bits&=~(1u<<j);
        if(mode==3&&sides[j]==2)bits&=~(1u<<j);
        int bonus=weight[j/2];
        target[j]=rup(20+bonus,1000000);
    }
    int end=degree==4?1000000:918000;
    if(degree==6){
        assert(n>=893100&&0<=slope&&slope<=300);
    }else{
        assert(degree==4&&n>=940000&&-50<=slope&&slope<=100);
        for(int i=0;i<3;i++)for(int j=22;j<=30;j++)assert(data4[i][j]==0);
    }
    assert(n<end);
    Cell b;
    b[5]={rat(n,1000000),rup(end,1000000)};
    Z r=rt(pt(K)-pt(b[5].l)*pt(b[5].l)).h;
    assert(r<rat(45,100));
    b[1]=b[3]=I(rt(pt(2*K)-pt(b[5].h)*pt(b[5].h)).l,K+r);
    b[2]=b[4]=pad(r);
    b[0]={0,PI+1};
    Z l=gapLow(b[5].l);
    printf("comparison slope %d/100 mode %d allowances %d %d millionths\n",slope,mode,allowance,small);
    printf("degree %d axis range %d to %d initial gaps %.10f %.10f\n",degree,n,end,l/double(K),(2*(PI+1)-(degree-1)*l)/double(K));
    fflush(stdout);
    bool pass=solve(b,bits);
    report();
    puts(pass?"PASS comparison minus P":"INCOMPLETE");
    return !pass;
}
