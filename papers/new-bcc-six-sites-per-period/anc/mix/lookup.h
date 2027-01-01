using Labelling=array<int,5>;
static unordered_map<int,vector<Labelling>> orders_cache;
const auto& labels(M E){
   int key=0,sz[5][5];
   for(int k=0;k<10;k++){
      int v=pop(E&block[k]);key=key*5+v;
      sz[a[4*k]][b[4*k]]=sz[b[4*k]][a[4*k]]=v;
   }
   auto &out=orders_cache[key];
   if(!out.empty())return out;
   Labelling p={0,1,2,3,4};
   int best=-1;
   do{
      int code=0;
      for(int k=0;k<10;k++)code=code*5+sz[p[a[4*k]]][p[b[4*k]]];
      if(code>best)best=code,out.clear();
      if(code==best)out.push_back(p);
   }while(next_permutation(p.begin(),p.end()));
   return out;
}
unordered_set<string> store;
using PP=pair<int,int>;
string code1(M E){
    auto &ord=labels(E);
    string out;
    for(auto P:ord){
       int n[10];PP u[10][4];
       for(int k=0;k<10;k++){
          int i=P[a[4*k]],j=P[b[4*k]],s=i<j?1:-1;
          int l=0;
          FOR(f,E&at[i]&at[j])u[k][l++]={s*dx[idx(f)],s*dy[idx(f)]};
          n[k]=l;
       }
       auto test=[&](PP A,PP C){
          auto [a1,b1]=A;auto [a2,b2]=C;
          int d=a1*b2-a2*b1;
          assert(d&&abs(d)<=2);
          string cur;cur.reserve(11+2*pop(E));
          cur+=char(abs(d));
          int r[5]={},s[5]={};
          PP v[10][4];
          for(int k=0;k<10;k++){
             for(int l=0;l<n[k];l++){
                auto [x,y]=u[k][l];
                v[k][l]={d*(b2*x-a2*y),d*(a1*y-b1*x)};
             }
             sort(v[k],v[k]+n[k]);
          }
          int have=1;
          for(int it=0;it<4;it++){
             for(int k=0;k<10;k++)if(n[k]){
                int i=a[4*k],j=b[4*k],z=1;
                if(((have>>i)^(have>>j))&1){
                   if(have>>j&1)swap(i,j),z=-1;
                   r[j]=r[i]+z*v[k][0].first;
                   s[j]=s[i]+z*v[k][0].second;
                   have|=1<<j;break;
                }
             }
          }
          assert(have==31);
          for(int k=0;k<10;k++){
             int i=a[4*k],j=b[4*k];
             cur+=char(n[k]);
             for(int l=0;l<n[k];l++){
                int x=v[k][l].first+r[i]-r[j],y=v[k][l].second+s[i]-s[j];
                assert(abs(x)<100&&abs(y)<100);
                cur+=char(100+x);cur+=char(100+y);
             }
          }
          if(out.empty()||out>cur)out.swap(cur);
       };
       auto sub=[](PP u,PP v)->PP{return {u.first-v.first,u.second-v.second};};
       if(n[0]>=3){
          for(int i=0;i<3;i++){
             PP A=sub(u[0][(i+1)%3],u[0][i]),C=sub(u[0][(i+2)%3],u[0][i]);
             test(A,C);test(C,A);
          }
       }else{
          if(n[0]<2){test({1,0},{0,1});continue;}
          PP A=sub(u[0][1],u[0][0]),C;
          bool found=false;
          for(int k=1;k<10;k++)if(n[k]==2){
             C=sub(u[k][1],u[k][0]);
             if(cross(A,C)){found=true;break;}
          }
          if(!found){
             if(abs(A.first)==1)C={0,1};
             else{assert(abs(A.second)==1);C={1,0};}
          }
          assert(abs(cross(A,C))<=2);
          for(int i:{-1,1})for(int j:{-1,1})test({i*A.first,i*A.second},{j*C.first,j*C.second});
       }
    }
    assert(!out.empty());return out;
}
