#include "simple.h"
int main(){
  for(int l=6;l<=30;l++){
      ifstream f("g"+to_string(l),ios::binary);
      assert(f);
      Code c;
      while(f.read((char*)c.data(),30)){Full p;p.work(c);}
      assert(f.eof()&&f.gcount()==0);
      cout<<l<<" |";for(auto j:counters)cout<<" "<<j;
      cout<<" |";for(auto j:tmp)cout<<" "<<j;cout<<endl;
  }
  assert(counters[0]==49645&&counters[19]+counters[20]+counters[21]==0);
  cout<<"PASS"<<endl;
}
