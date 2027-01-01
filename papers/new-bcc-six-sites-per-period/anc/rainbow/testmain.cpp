#include "test.cpp"
int main(int argc,char**argv){
 assert(argc==2);anchor=atoi(argv[1]);assert(full(anchor));big=size1(anchor);ini();gen();symgen();make();patterns();
 int k=0;for(auto&p:okpat){
    k++;run(p);
 }
 report();
 for(int i=1;i<=4;i++)cout<<"certified "<<i<<" "<<cert[i]<<endl;
}
