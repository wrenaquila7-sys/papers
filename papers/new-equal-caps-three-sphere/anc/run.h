#include "shapes.h"
#include "middle.h"
#include "base.h"
#include "cap.h"
#include "edge.h"
#include "param.h"
#include "low.h"
#include "tail.h"

int main(){
 elementary();
 for(auto j:bins)assert((3*j.B0-2*j.A0).pos());
 ifstream f("tab.txt");assert(f.good());Model m(f,false),q(f,true);
 tet(); edges(q);
 capchecks(m);capchecks(q);
 basecheck(q);basecheck(m);middle(q);
 lowpost(m);lowpost(q);lowpre(m);lowpre(q);
 for(int i=0;i<5;i++)lowknot(q,i);
 lowknot(m,0);
 shapes(m,2);shapes(q,1);shapes(q,0);
 Batch H;
 params(m,H);tail(m,H);params(q,H);tail(q,H);
 cout<<"PASS "<<calls<<" interval nodes"<<endl;
}
