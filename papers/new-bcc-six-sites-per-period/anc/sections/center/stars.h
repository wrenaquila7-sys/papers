constexpr int b=7;
U spokes;
vector<U> ways[Q];
long long branches[12];
void addfan(int i,const vector<int>&v,U h){
    Star s;s.inside=h&~(rim|slit);
    for(int j=1;j<v.size();j++){
       int m=face(i,v[j-1],v[j]);
       if(!count_f[m]||count_f[m]>=6)return;
       s.faces.push_back(m);
    }
    opts[i].push_back(s);
}
void fans(U all){
    branches[4]++;
    for(int i=0;i<N;i++){
       opts[i].clear();stepord[i]=i;
       if(i==b&&!active){
           opts[i].push_back(Star{});continue;
       }
       int adj=0;U req=0;
       for(int j=0;j<N;j++)if(j!=i&&edge(i,j)&(all^twice)){
          adj|=1<<j;req|=edge(i,j)&(slit|rim);
       }
       for(int u=adj;u;u=(u-1)&adj){
          int x=popcount(unsigned(u));
          if(x<(i==b?3:2))continue;
          U h=0;for(int y=u;y;y&=y-1)h|=edge(i,low(y));
          if(req&~h)continue;
          vector<int> v;
          if(i==b){
             for(int y=u;y;y&=y-1)v.push_back(low(y));
             v.push_back(v.front());addfan(i,v,h);
          }else{
             for(int y=1;y<b;y++)if(u>>((i+y)%b)&1)v.push_back((i+y)%b);
             if(u>>b&1)for(int j=1;j<v.size();j++){
                auto w=v;w.insert(w.begin()+j,b);addfan(i,w,h);
             }
             else addfan(i,v,h);
          }
       }
       if(opts[i].empty())return;
    }
    sort(stepord,stepord+N,[](int i,int j){return opts[i].size()<opts[j].size();});
    branches[5]++;
    select_stars(0,0);
}
bool can(int i,int j,U a){
    if(j==i+1)return true;
    if(!(edge(i,j)&a))return false;
    for(int k=i+1;k<j;k++)if(can(i,k,a)&&can(k,j,a))return true;
    return false;
}
void choose_diags(int i,int stars,U odd,U once,U twice0,U all){
    if(i==chosen.size()){
       if(odd)return;
       active=stars==0;
       if(!active&&(stars!=2||!can(0,b-1,all)))return;
       slit=all^(rim|once);
       if(slit&&(!active||popcount(slit)>1||!(slit&spokes)))return;
       twice=twice0;
       assert((twice&once)==twice);
       assert(popcount(once)+popcount(twice)==R+!active);
       branches[3]++;fans(all);return;
    }
    int m=chosen[i],r=1;
    while(i+r<R&&chosen[i+r]==m)r++;
    for(U x:ways[m]){
        int next=stars+r*(popcount(x)==3);
        if(next>2||x&twice0||(r>=2&&x&odd&once)||(r>=3&&x&once)||(r==4&&x&odd)||r>4)continue;
        U o=odd,y=once,z=twice0;
        for(int j=0;j<r;j++){
           U t=o&x;z|=y&t;y|=t;o^=x;
        }
        choose_diags(i+r,next,o,y,z,all);
    }
}
void test(U all){
    if((rim&all)!=rim||popcount(all)>20||popcount(all&spokes)<3)return;
    branches[0]++;
    vector<int> v=chosen;sort(v.begin(),v.end());
    for(int j=1;j<14;j++){
       vector<int> w;
       for(int y:v)w.push_back(perm[j][y]);sort(w.begin(),w.end());
       if(w<v)return;
    }
    branches[1]++;
    fill(count_f,count_f+Q,0);fill(weight,weight+N*N,0);
    for(int m:chosen){
       for(U z=allpairs[m];z;z&=z-1)weight[countr_zero(z)]++;
       for(int r=m;r;r&=r-1)if(++count_f[m^(r&-r)]>6)return;
    }
    int rf=0;for(int f=0;f<Q;f++)if(f>>b&1)rf+=count_f[f];
    if(rf<6)return;
    auto old=chosen;
    chosen=v;branches[2]++;
    choose_diags(0,0,0,0,0,all);
    chosen=old;
}
void gen(int i,U all){
    if(chosen.size()==R){test(all);return;}
    if(popcount(all)>20||popcount(rim&~all)>3*((R-(int)chosen.size())/2))return;
    for(int j=i;j<(int)quads.size();j++){
       int m=quads[j];
       chosen.push_back(m);chosen.push_back(m);
       gen(j,all|allpairs[m]);
       chosen.pop_back();chosen.pop_back();
    }
}
void start(){
    U e=0;for(int m:chosen)e|=allpairs[m];
    gen(0,e);
}
#include "../more/odd12.h"
int main(){
 R=12;
 for(int i=0;i<b;i++)rim|=edge(i,(i+1)%b),spokes|=edge(i,b);
 for(int m=0;m<Q;m++){
    vector<int> v;
    for(int i=0;i<N;i++)if(m>>i&1){
       for(int j:v)allpairs[m]|=edge(i,j);
       v.push_back(i);
       for(int z=0;z<14;z++)perm[z][m]|=1<<(i==b?b:(z+b+(z>=b?-i:i))%b);
    }
    if(v.size()!=4)continue;
    quads.push_back(m);
    if(v[3]!=b)ways[m].push_back(edge(v[0],v[2])|edge(v[1],v[3]));
    else{
       for(int i=0;i<3;i++){
          U s=edge(b,v[i])|edge(v[(i+1)%3],v[(i+2)%3]);
          if(!(s&rim))ways[m].push_back(s);
       }
       ways[m].push_back(spokes&allpairs[m]);
    }
 }
 cases12();
 cout<<"branches ";for(auto t:branches)cout<<t<<" ";cout<<endl;
 cout<<"checks ";for(auto t:stats[R])cout<<t<<" ";cout<<endl;
 cout<<"elapsed "<<double(clock())/CLOCKS_PER_SEC<<endl;assert(stats[R][7]==0);
}
