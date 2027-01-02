// Sup norms, cutoffs, and checks at the control boxes.
#define main continuum_entry
#include "continuum.cpp"
#undef main
int main(){
    populate();readTable();
    CHECK((PI/11).r< -Qall.l&&(PI/13).r<Qall.r);
    constexpr int m=256,d=160,k=1024;
    array<V,m> z,y;
    array<V,d> a;
    array<V,k> l;
    for(int j=0;j<m;j++){B x=section(B(0,PI.r),j,m);z[j]=cs(x);y[j]=cs(3*x);}
    for(int i=0;i<d;i++){B x=section(B(0,PI.r*.5),i,d);a[i]={2*cs(x).x,2*cs(3*x).x};}
    for(int i=0;i<k;i++){B x=section(B(0,PI.r*.5),i,k);l[i]={cs(x).x,cs(3*x).x};}
    double L=0,G=0,O=0;
    for(int j=0;j<128;j++){
        B q=section(Qall,j,128),r[9];
        for(int i=0;i<9;i++)r[i]=coefficient(rows[i],q);
        for(auto t:l)L=max(L,(r[0]*t.x+r[1]*t.y).norm());
        O=max(O,(2*(B(r[0].norm())+B(r[1].norm())/3)/PI).r);
        for(int t=0;t<m;t++){
            V s{r[2]*z[t].x+(r[3]+r[7])*y[t].x-(r[4]+r[8])*y[t].y,
                r[5]*z[t].x-r[6]*z[t].y};
            for(auto v:a)G=max(G,inner(v,s).norm());
        }
    }
    printf("L<=%.12g, osc<=%.12g, G<=%.12g\n",L,O,G);
    CHECK(L<.703&&G<.222&&O<.449);
    show("C1",3*B(G)/(1-B(L)));
    CHECK((3*B(G)/(1-B(L))).r<2.24);
    B M0=1.5*b;
    for(double ep:{.285602,.185,.13}){
        B R=cs(ep*.5).x/cs(ep).x;
        B S=3*(B(ep)*.449/4+b*square(ep)*.222);
        printf("endpoint %.6f\n",ep);
        show("R^2+S",square(R)+S);
        CHECK((square(R)+S).r<M0.l);
        if(ep==.185){
            B u=B(1.001)*(R+root(square(R)-square(.999)))+S;
            show("diameter strip",u);CHECK(u.r<M0.l);
        }
        if(ep==.13){
            V g=cs(1.29);
            B area=(M0-S)/square(R),F=g.y*(1+g.x);
            show("A0-F",area-F);CHECK(area.l>F.r);
            B slope=g.y/root(1-square(R*g.y));
            B crude=B(3)*.449/(4*b*ep)+B(3)*.222;
            B fine=3*(B(.703)*slope*(.375/cs(ep).x)/(2*b)+.222);
            show("large-q cost",crude);show("small-q cost",fine);
            CHECK(crude.r<4.2&&fine.r<4.2);
        }
    }
    for(double a:{-.857,.524}){
        B r=.5*square(1-square(a)/24)+square(1-square(a)/6)-max(0.,a)/(4*b);
        show("deficit factor",r); CHECK(r.l>1.24);
    }
    B rs=.375/cs(.285602).x;CHECK((1.5*(2*rs+square(.285602)*square(rs))).r<1.2);
    // Actual order 11. Compare the nearest normals and the simultaneous change of two.
    Val q=-PI/11,h=.226;
    array<Val,3> t{.002,-.002,1.05};
    Obj<Val> score;CHECK(objective(q,t,h,score));
    show("test scaled objective excess",score.val.f-target(q).f); CHECK((score.val.f-target(q).f).l>.017);
    for(Normals j:{Normals{{1,-1,1}},Normals{{1,1,1}},Normals{{-1,-1,1}},Normals{{1,-1,3}},Normals{{-1,1,1}}}){
        Val v;CHECK(support(q,t,h,j,v));show("test support excess",v.f); CHECK((j.j[0]==-1&&j.j[1]==1)?v.f.l>.03:v.f.r<-.002);
    }
    for(int n:{5,7}){
        Val q0=(n==5?-PI:PI)/n;
        B x=contact(q0).f;
        array<Val,3> t0{x,.5,1-x};
        B r=1+square(q0.f)*height(q0,t0,1).f;
        B e=q0.f.norm(),R=cs(e*.5).x/cs(e).x;
        B bound=r*cs(e*.5).y+B((R-r).norm())+r*(e*x).norm();
        B half=R*cs(e).y;
        show("small-order x",x);show("first side bound",bound);show("half-side",half);
        CHECK(bound.r<half.l);
        if(n==7)CHECK(bound.l>.302&&bound.r<.303);
        else CHECK(bound.r<.495&&(B(1)-x).r<.988);
    }
    puts("PASS caps");
    return 0;
}
