#define main cylinder_main
#include "wide.cpp"
#undef main
using U=uint64_t;
int symm[14][256],R;
U pairs8[256],rim;
vector<int> order,chosen;
vector<U> ways[256];
U bit(int i,int j){return 1ULL<<(8*min(i,j)+max(i,j));}
long long counts[12][12];
bool cover(int i,U once,U twice,U want){
  if(i==chosen.size())return !once&&twice==want;
  int x=chosen[i],k=1;
  while(i+k<chosen.size()&&chosen[i+k]==x)k++;
  for(U e:ways[x])if(!(e&(twice|rim))){
     if(k>1){
        if(k==2&&!(once&e)&&cover(i+k,once,twice|e,want))return true;
     }else if(cover(i+1,once^e,twice|(once&e),want))return true;
  }
  return false;
}
bool can(int i,int j,U support){
   if(j-i<=1)return true;
   if(!(bit(i,j)&support))return false;
   for(int k=i+1;k<j;k++)if(can(i,k,support)&&can(k,j,support))return true;
   return false;
}
void test8(U e){
  if((rim&e)!=rim||popcount(e)!=R+8)return;
  counts[R][1]++;
  vector<int> s=chosen;
  sort(s.begin(),s.end());
  for(int g=1;g<14;g++){
     vector<int> t;for(int m:s)t.push_back(symm[g][m]);
     sort(t.begin(),t.end());if(t<s)return;
  }
  counts[R][2]++;
  if(!can(0,6,e))return;
  if(!cover(0,0,0,e^rim))return;
  counts[R][3]++;
  cells.clear();tri.clear();edges.clear();
  for(int m:chosen){
     Face v;
     for(int j=m;j;j&=j-1)v.push_back({countr_zero(unsigned(j)),0});
     add(v,1);
  }
  Fit p(7,7);
  set<Edge> boundary;
  for(int i=0;i<7;i++){
     p.wedge(i,(i+1)%7,1);
     boundary.insert(edge(i,(i+1)%7));
  }
  Fans f(7,boundary,p);
  bool ok=f.run();
  counts[R][4]+=f.tried;counts[R][5]+=f.kept;counts[R][6]+=f.failed;
  if(!ok&&counts[R][6]<40){
     cout<<"bad";for(int m:s)cout<<" "<<m;
     cout<<" "<<f.failed<<endl;
  }
}
void choose8(int i,U e){
  if(chosen.size()==R){test8(e);return;}
  for(int j=i;j<(int)order.size();j++){
     int m=order[j];
     if(popcount(e|pairs8[m])>R+8)continue;
     chosen.push_back(m);chosen.push_back(m);
     choose8(j+1,e|pairs8[m]);
     chosen.pop_back();chosen.pop_back();
  }
}
int main(){
 for(int i=0;i<7;i++)rim|=bit(i,(i+1)%7);
 for(int m=0;m<256;m++){
    vector<int> v;
    for(int i=0;i<8;i++)if(m>>i&1){
       for(int j:v)pairs8[m]|=bit(i,j);
       v.push_back(i);
       for(int g=0;g<14;g++)symm[g][m]|=1<<(i==7?7:(g+7+(g>=7?-i:i))%7);
    }
    if(v.size()!=4)continue;
    order.push_back(m);
    if(v[3]<7)ways[m].push_back(bit(v[0],v[2])|bit(v[1],v[3]));
    else{
       U stars=0;
       for(int i=0;i<3;i++){
          int j=(i+1)%3,k=(i+2)%3;stars|=bit(v[i],7);
          ways[m].push_back(bit(v[i],7)|bit(v[j],v[k]));
       }
       ways[m].push_back(stars);
    }
 }
 R=10;choose8(0,0);
 R=11;
 for(int m=0;m<256;m++)if(popcount(unsigned(m))==5){
    chosen.clear();for(int s=m;s;s&=s-1)chosen.push_back(m^(s&-s));
    choose8(0,pairs8[m]);
 }
 for(int r:{10,11}){
    cout<<"result "<<r;
    for(auto v:counts[r])cout<<" "<<v;
    cout<<" longest "<<most<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
 assert(!counts[10][6]&&!counts[11][6]);
}
