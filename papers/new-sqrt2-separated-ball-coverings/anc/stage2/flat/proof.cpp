#include "shape.h"
#include "slopes.h"
using namespace mix;
using Cell=array<I,5>;
long long visits,tests,scored,skip,per[14];
double next_check=5;
int deepest;
I a=I(rt(frac(1,2)).l,rt(frac(1,2)).h+rup(1,2000000));
Axis axis(a);
int rep[14];
double elapsed(){return double(clock())/CLOCKS_PER_SEC;}
void report(){
    printf("visits %lld wedges %lld tests %lld skip %lld depth %d sec %.2f byrow",visits,scored,tests,skip,deepest,elapsed());
    for(auto k:per)printf(" %lld",k);
    puts("");fflush(stdout);
}
void dump(const Cell& c){
    for(auto x:c)printf(" [%.10f %.10f]",x.l/double(K),x.h/double(K));
    puts("");
}
Z lower(const J& t){
    Z v=t.lo();
    for(int i=0;i<D;i++)v+=max(Z(0),t.c[quad(i,i)]);
    return v;
}
bool solve(Cell c,unsigned bits,int depth=0){
    visits++;
    if((visits&32767)==0&&elapsed()>next_check){report();next_check=elapsed()+30;}
    deepest=max(deepest,depth);
    int j=0;
    auto weight=[](int i){return i?3:2;};
    for(int i=1;i<D;i++)if((c[i].h-c[i].l)*weight(i)>(c[j].h-c[j].l)*weight(j))j=i;
    if(c[j].h-c[j].l<=K/8){
        try{
            Spoke b(axis,box(1,c[1]),box(2,c[2]));
            if(!b.ok)return true;
            Spoke d(axis,box(3,c[3]),box(4,c[4]));
            if(!d.ok)return true;
            Wedge w;
            J t=box(0,c[0]);
            if(!wedge(axis,b,d,t,w))return true;
            scored++;w.features();
            unsigned todo=0;
            J unitprice=frac(4,5)*(t-J(fracpi(1,3)));
            J dev=t-J(frac(145752,100000));
            J lift[3]={J(0),frac(slopes[1],100)*dev,frac(slopes[2],100)*dev};
            for(unsigned m=bits;m;m&=m-1){
                int row=countr_zero(m);assert(rep[row]>0);
                tests++;per[row]++;
                J v=-unitprice-w.dot(0,marks[rep[row]],1);
                for(int l=0;l<3;l++)if(loss[l][row]>=0){
                    if(lower(v+lift[l])<rup(-loss[l][row],10000)){
                        if(depth>=92){
                            printf("unresolved %d %d %.10f\n",row,l,lower(v+lift[l])/double(K));
                            dump(c);
                            return false;
                        }
                        todo|=1u<<row;break;
                    }
                }
            }
            bits=todo;
            if(!bits)return true;
        }catch(int){skip++;}
    }
    assert(depth<96);
    Z mid=c[j].l+(c[j].h-c[j].l)/2;
    assert(mid>c[j].l&&mid<c[j].h);
    Cell other=c;c[j].h=mid;other[j].l=mid;
    return solve(c,bits,depth+1)&&solve(other,bits,depth+1);
}
int main(){
    static_assert(slopes[0]==0);
    startup();
    unsigned bits=0;
    for(int m=2;m<=62;m+=2){
        int j=marks[m].row[0];
        rep[j]=m;bits|=1u<<j;
    }
    assert(bits==16383-4096);
    for(int j=0;j<14;j++)printf(" %d",rep[j]);
    puts("");fflush(stdout);
    Cell c;
    c.fill({3*K/4,3*K/2});
    c[0]={rat(54,100),rup(1912,1000)};
    bool pass=solve(c,bits);
    report();puts(pass?"PASS slope bounds":"INCOMPLETE");
    return !pass;
}
