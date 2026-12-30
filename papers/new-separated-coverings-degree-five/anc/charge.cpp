#include "local.h"
#ifndef FLOOR
#define FLOOR 0
#endif
static_assert(FLOOR<=0 || (LOW_MAX<=890 && HIGH_MIN>=1210));
constexpr Z goal=FLOOR*(K/1000);
#include <ctime>
#include <cinttypes>
// Full A interval including boxes touching the flat end.
using ThreeJ=array<J,3>;
Z nodes=0,leaves[5]={};
int depth=0;
bool pass(int i){leaves[i]++;return true;}

bool certify(Six &b){
    // First shrink or exclude using necessary conditions only.
    {
        I &A=b[0],&s=b[1],&w=b[2],&p=b[3],&Q=b[4],&r=b[5];
        s.b=min({s.b,(1-A).b,((A+point(4*Es))/3).b});
        if(s.a>s.b)return pass(1);
        I B=(3-3*s-A)/2,l=(A-3*s+point(4*Es))/4;
#ifdef FOUR_SHORT
        if(B.a>11*K/10)return pass(1);
#endif
        B.a=max(B.a,small);
        if(B.a>B.b||l.b<0)return pass(1);
        p.b=min({p.b,(q(3,2)-B).b,rt(3*s*A).b,(B-point(small)).b});
        w.b=min({w.b,(2*l).b,(B-A).b});
        if(w.a>w.b||p.a>p.b)return pass(1);
        Q.b=min({Q.b,(l+w/2).b,rt(3*s*(B-w)).b});
        Z limit=min((l-w/2).b,rt(3*s*(B+w)).b);
        r.a=max(r.a,-limit);r.b=min(r.b,limit);
        if(Q.a>Q.b||r.a>r.b)return pass(1);
        I R=rt(sq(p)+sq(w)),d=sq(Q)+sq(r);
        s.a=max({s.a,((sq(p)+d)/(3*point(3*K/2+2*Es))).a,(d/(3*(B+R))).a,
                 A.a>0 && A.a*4>=A.b && p.b<=16*A.a ? ((sq(p)/A+d*sq(1-p/A)/(B+R))/3).a : Z(0)});
        if(s.a>s.b)return pass(1);
        constexpr Z e=K/10000;
        if(A.a>=3*K/5-e&&A.b<=3*K/5+e&&s.b<=e&&w.b<=e&&p.b<=e&&Q.b<=e&&r.absmax()<=e)
            return pass(2);
    }
    J A=var(0,b[0]),s=var(1,b[1]),w=var(2,b[2]),p=var(3,b[3]),Q=var(4,b[4]),r=var(5,b[5]);
    J B=q(1,2)*(J(3)-3*s-A);
    ThreeJ a={A,B-w,B+w},c={p,Q,r};
    J D=A*(sq(B)-sq(p)-sq(w))-(B-w)*sq(Q)-(B+w)*sq(r)+2*p*Q*r;
    if(D.hi()<=0||D.lo()>K)return pass(1);
    // Direct interval test for the flat end, including boxes with D=0.
    if(A.lo()<K/5 && D.lo()<K/32){
        I det(max(Z(0),D.lo()),D.hi());
        I B0(B.lo(),B.hi()),p0=b[3],Q0=b[4],r0=b[5],w0=b[2];
        I Z0=sq(B0)-sq(w0)-sq(p0),d0=sq(Q0)+sq(r0);
        I dc=(B0+w0)*sq(Q0)+(B0-w0)*sq(r0)-2*p0*Q0*r0;
        I M=3*b[1]*Z0-dc;
        I N=sq(p0*(Z0+d0)-2*B0*Q0*r0);
        if(M.b<0 || (det*M).b<N.a)return pass(1);
        if(M.b>0)det.a=max(det.a,(N/point(M.b)).a);
        if(det.a>det.b)return pass(1);
        I sd=rt(det);
        I ysd=q(27,2)*b[1]+q(2,5)*(B0-2*b[0]);
        Z ans[2]={(point(sd.a)*ysd).a,(point(sd.b)*ysd).a};
        J middle=q(1,2)*(A+B);
        for(int i=0;i<3;i++){
            int j=(i+1)%3,h=(i+2)%3;
            J v=i==0?B:i==1?middle+q(1,2)*w:middle-q(1,2)*w;
            J core=i==0?B*(2*A-B)+sq(w)+sq(p)-sq(Q)-sq(r):
                 sq(B)-sq(w)-sq(p)+(i==1?-2:2)*(A*w)+sq(c[i])-sq(c[3-i]);
            J odd=2*(a[i]*c[i]-c[j]*c[h]);
            for(int k=0;k<2;k++){
                int sign=k?-1:1;
                J L=v+sign*c[i],P=core+sign*odd;
                if(L.hi()<small||L.lo()>3*K/2)return pass(1);
                I len(max(small,L.lo()),min(3*K/2,L.hi()));
                if(P.lo()<=K/1000&&P.hi()>=-K/1000)return false;
                I absP=P.lo()>0?I(P.lo(),P.hi()):I(-P.hi(),-P.lo());
                I c0=rt(8*len)/absP;
                if((c0*sd).b>11*K/10)return false;
                // atan(c*x)/x lies in [c_lo/(1+c_lo^2 Dmax/3),c_hi].
                Z cl=(point(c0.a)/(1+sq(point(c0.a))*point(det.b)/3)).a;
                I at[2]={I(cl,c0.b)*point(sd.a),I(cl,c0.b)*point(sd.b)};
                if(P.hi()<0){at[0]=pi-at[0];at[1]=pi-at[1];}
                Z low[2]={1000*K,1000*K};
                auto eval=[&](Z z,const Row& row){
                    for(int side=0;side<2;side++){
                        auto u=prices(row,at[side],z);
                        for(I entry:u)low[side]=min(low[side],entry.a);
                    }
                };
                eval(len.a,interp(len.a));eval(len.b,interp(len.b));
                for(int j=0;j<39;j++)if(knot[j]>len.a&&knot[j]<len.b)eval(knot[j],table[j]);
                for(int j=0;j<2;j++)ans[j]+=low[j];
            }
        }
        if(min(ans[0],ans[1])>goal)return pass(4);
        if(D.lo()<K/1250)return false;
    }
    if(D.lo()<(8)*(K/10000)||a[1].v.a<=0||(a[1].v*a[2].v-sq(p.v)).a<=0)return false;
    // 3s >= 2c'u - u'Mu for every u. Choose a nearby point to M^-1 c.
    Three u;
    for(int i=0;i<3;i++){
        int j=(i+1)%3,k=(i+2)%3;
        I v=(c[i].v*(a[j].v*a[k].v-sq(c[i].v)+sq(c[j].v)+sq(c[k].v))
            -c[j].v*c[k].v*(a[j].v+a[k].v))/D.v;
        u[i]=point(clamp(v.mid(),-2*K,2*K));
    }
    J H=3*s;
    for(int i=0;i<3;i++){
        int j=(i+1)%3,k=(i+2)%3;
        H=H+u[i]*(u[i]*a[i]-2*c[i])+u[j]*(2*u[k]*c[i]);
    }
    if(H.hi()<0)return pass(1);
    J SD=sqrtJ(D);
    if(SD.lo()<=K/40)return false;
    J sum,L[6],theta[6];
    J middle=q(1,2)*(A+B);
    for(int i=0;i<3;i++){
        int j=(i+1)%3,h=(i+2)%3;
        J v=i==0?B:i==1?middle+q(1,2)*w:middle-q(1,2)*w;
        J core=i==0?B*(2*A-B)+sq(w)+sq(p)-sq(Q)-sq(r):
             sq(B)-sq(w)-sq(p)+(i==1?-2:2)*(A*w)+sq(c[i])-sq(c[3-i]);
        J odd=2*(a[i]*c[i]-c[j]*c[h]);
        for(int k=0;k<2;k++){
            int z=2*i+k;int sign=k?-1:1;
            L[z]=v+sign*c[i];
            if(L[z].hi()<small||L[z].lo()>3*K/2)return pass(1);
            if(L[z].lo()<=K/5)return false;
            J P=core+sign*odd,Y=SD*sqrtJ(8*L[z]);
            if(!angle(P,Y,theta[z]))return false;
            sum=sum+theta[z];
        }
    }
    static_assert(!seven);
#ifdef FOUR_SHORT
    if(any_of(L,L+6,[](const J& v){return v.lo()>11*K/10;}))return pass(2);
    if(count_if(L,L+6,[](const J& v){return v.lo()<=925*(K/1000);})<4)return pass(2);
#endif
    if(all_of(L,L+6,[](const J& v){return v.lo()>LOW_MAX*(K/1000) && v.hi()<HIGH_MIN*(K/1000);}))return pass(2);
    J A0=om*(sum-J(2*pi));
    J rho=A0*inv(SD)-J(vc);
    rho.e=0; // Replace by tangent, a lower bound by convexity on the positive cone.
    J bound=rho*SD,direct=A0-vc*SD;
    if(direct.e<bound.e)bound=direct;
    Bundle t;
    t.base=affine(bound);t.base.v-=goal;
    for(int i=0;i<6;i++)if(!edge(L[i],theta[i],t.p[i]))return pass(1);
#ifdef TILT
    // Check the disjunction one qualifying edge at a time.
    Plane prior=t.base;
    if(t.bound(H))return pass(3);
    constexpr bool short_side=HIGH_MIN>1500;
    static_assert(short_side || LOW_MAX<MINLEN);
    constexpr Z cut=(short_side ? LOW_MAX : HIGH_MIN)*(K/1000);
    for(int i=0;i<6;i++){
        if(short_side ? L[i].lo()>cut : L[i].hi()<cut)continue;
        J gap=short_side ? L[i]-J(point(cut)) : J(point(cut))-L[i];
        bool ok=false;
        for(int j:{22,10,5,30,2,45}){
            t.base=prior;
            t.base.add(affine(q(j,10)*gap));
            if(t.bound(H)){ok=true;break;}
        }
        if(!ok)return false;
    }
    return pass(3);
#else
    return t.bound(H) ? pass(3) : false;
#endif
}

void show(const Six &b){
    for(I x:b)printf(" [%" PRId64 ",%" PRId64 "]",x.a,x.b);
    printf("\n");
}
bool walk(Six b,int lev){
    depth=max(lev,depth);nodes++;
    if(nodes%200000==0){
        printf("nodes %" PRId64 " sec %.2f level %d near %" PRId64 "\n",
            nodes,clock()*1./CLOCKS_PER_SEC,lev,leaves[2]);fflush(stdout);
    }
    if(certify(b))return true;
    int k=0;W best=-1;
    constexpr int weights[]={3,13,2,2,2,2};
    for(int i=0;i<6;i++){
        W t=W(b[i].width())*weights[i];
        if(t>best){best=t;k=i;}
    }
    if(lev>122||b[k].width()<2||nodes>8000000){
        printf("STOP level %d",lev);show(b);return false;
    }
    Z mid=b[k].mid();
    Six a=b;a[k].b=mid;b[k].a=mid;
    return walk(a,lev+1)&&walk(b,lev+1);
}
int main(){
    init();
    printf("MINLEN=%d LOW_MAX=%d HIGH_MIN=%d FLOOR=%d",MINLEN,LOW_MAX,HIGH_MIN,FLOOR);
#ifdef TILT
    printf(" TILT");
#endif
#ifdef FIVE_ONLY
    printf(" FIVE_ONLY");
#endif
#ifdef FOUR_SHORT
    printf(" FOUR_SHORT");
#endif
    printf("\n");fflush(stdout);
    Six b={I(0,K),I(0,K-small),I(0,K/2+2*Es),I(0,(3*K/2-small)/2),I(0,K/2+2*Es),I(-K/2-2*Es,K/2+2*Es)};
    bool done=walk(b,0);
    printf("%s nodes %" PRId64 " depth %d sec %.2f leaves %" PRId64 " %" PRId64 " %" PRId64 "\n",
        done?"BODY":"INCOMPLETE",nodes,depth,clock()*1./CLOCKS_PER_SEC,leaves[1],leaves[2],leaves[3]);
    if(done)assert(nodes+1==2*(leaves[1]+leaves[2]+leaves[3]+leaves[4]));
    printf("direct %ld\n",leaves[4]);
    return done?0:1;
}
