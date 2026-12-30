#define CHECK_SEVEN
#include "../../stage1/four/bounds.h"
#include <ctime>
#include <cinttypes>
// Quantified inactive reserve in the body A >= .012.
using ThreeJ=array<J,3>;
int MULT=0;
Z nodes=0,leaves[4]={};
int depth=0;
bool pass(int i){leaves[i]++;return true;}

bool certify(Six &b){
    // First shrink or exclude using necessary conditions only.
    {
        I &A=b[0],&s=b[1],&w=b[2],&p=b[3],&Q=b[4],&r=b[5];
        s.b=min({s.b,(1-A).b,(A/3).b});
        if(s.a>s.b)return pass(1);
        I B=(3-3*s-A)/2,l=(A-3*s)/4;
        B.a=max(B.a,3*K/4);
        if(B.a>B.b||l.b<0)return pass(1);
        p.b=min({p.b,(q(3,2)-B).b,rt(3*s*A).b,(B-q(3,4)).b});
        w.b=min({w.b,(2*l).b,(B-A).b});
        if(w.a>w.b||p.a>p.b)return pass(1);
        Q.b=min({Q.b,(l+w/2).b,rt(3*s*(B-w)).b});
        Z limit=min((l-w/2).b,rt(3*s*(B+w)).b);
        r.a=max(r.a,-limit);r.b=min(r.b,limit);
        if(Q.a>Q.b||r.a>r.b)return pass(1);
        I R=rt(sq(p)+sq(w)),d=sq(Q)+sq(r);
        s.a=max({s.a,(2*(sq(p)+d)/9).a,(d/(3*(B+R))).a,
                 ((sq(p)/A+d*sq(1-p/A)/(B+R))/3).a});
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
    if(D.lo()<(seven ? 5 : 15)*(K/1000)||a[1].v.a<=0||(a[1].v*a[2].v-sq(p.v)).a<=0)return false;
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
    if(SD.lo()<=K/20)return false;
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
            if(L[z].hi()<3*K/4||L[z].lo()>3*K/2)return pass(1);
            if(L[z].lo()<=K/5)return false;
            J P=core+sign*odd,Y=SD*sqrtJ(8*L[z]);
            if(!angle(P,Y,theta[z]))return false;
            sum=sum+theta[z];
        }
    }
    Z request=0;
    for(int j=0;j<6;j++){
        if(theta[j].hi()<7*K/10||theta[j].lo()>102*K/100)continue;
        Z l=L[j].lo(),h=L[j].hi();
        if(l>85*K/100||h<810*K/1000)continue;
        Z t=max(7*K/10,theta[j].lo());
        Z amt=min(115*K/1000,102*K/100-t);
        request=max(request,(amt*MULT+999)/1000);
    }
    if(!request)return pass(2);
    J A0=om*(sum-J(2*pi));
    J rho=A0*inv(SD)-J(vc);
    rho.e=0; // Replace by tangent, a lower bound by convexity on the positive cone.
    J bound=rho*SD,direct=A0-vc*SD;
    if(direct.e<bound.e)bound=direct;
    Bundle t;
    t.base=affine(bound-2*H);t.base.v-=request;
    for(int i=0;i<6;i++)if(!edge(L[i],theta[i],t.p[i]))return pass(1);
    if(t.bound(H))return pass(3);
    if(depth>=99){
        printf("fail %.8f ",double(request)/K);
        for(int i=0;i<6;i++)printf(" T%.6f:t%.6f",double(L[i].lo())/K,double(theta[i].lo())/K);
        puts("");
    }
    return false;
}

void show(const Six &b){
    for(I x:b)printf(" [%" PRId64 ",%" PRId64 "]",x.a,x.b);
    printf("\n");
}
bool walk(Six b,int lev){
    depth=max(lev,depth);nodes++;
    if(nodes%500000==0){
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
    if(lev>99||b[k].width()<2||nodes>3000000){
        printf("STOP level %d",lev);show(b);return false;
    }
    Z mid=b[k].mid();
    Six a=b;a[k].b=mid;b[k].a=mid;
    return walk(a,lev+1)&&walk(b,lev+1);
}
int main(int argc,char **argv){assert(argc==2);MULT=atoi(argv[1]);assert(MULT>=100&&MULT<=600);
    init();
    Six b={I(seven ? 3*K/250 : 3*K/50,K),I(0,K/4),I(0,K/2),I(0,3*K/8),I(0,K/2),I(-K/2,K/2)};
    bool done=walk(b,0);
    printf("%s nodes %" PRId64 " depth %d sec %.2f leaves %" PRId64 " %" PRId64 " %" PRId64 "\n",
        done?"RAMP":"INCOMPLETE",nodes,depth,clock()*1./CLOCKS_PER_SEC,leaves[1],leaves[2],leaves[3]);
    if(done)assert(nodes+1==2*(leaves[1]+leaves[2]+leaves[3]));
    return done?0:1;
}
