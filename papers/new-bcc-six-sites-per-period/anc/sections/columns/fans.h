struct Fans{
 set<Edge> wall,mark;
 map<Edge,int> weight;
 map<Face,int> n,sig;
 map<Face,vector<int>> apex;
 int b;
 long long tried=0,kept=0,extra=0,failed=0;
 vector<vector<int>> fans[8];
 vector<Edge> used;
 int sz;
 Fit base;
 Fans(int b0,const set<Edge>&w,const Fit&p):b(b0),base(p){
    wall=mark=w;
    sz=0;
    for(auto &[t,l]:cells){
       sz+=l;assert(t.size()==4);
       for(int i=0;i<4;i++){
          Face v=t;v.erase(v.begin()+i);n[norm(v)]+=l;
          for(int j=0;j<i;j++)weight[line(t[j],t[i])]+=l;
       }
    }
    for(auto &[f,x]:n){assert(x%2==0);x/=2;}
 }
 void verify(int s){
    tried++;
    for(auto &[f,x]:n){
       int d=0;
       for(int i=0;i<3;i++)for(int j=0;j<i;j++)d+=mark.count(line(f[i],f[j]));
       if(x+sig[f]>max(1,d))return;
    }
    int C=16*(s+sz),B=s*1024,sum=s;
    Fit p=base;
    p.C=C;p.B=B;
    for(auto [e,w]:weight){
       int k=w+4*mark.count(e);sum+=k;
       if(k<3)return;
       if(mark.count(e)){
          int t=wall.count(e)?2:3;
          if(k<2*t)return;
          p.B+=1024*t*(k-t)/k;
       }
       p.add(e,k);
    }
    assert(sum==6*(s+sz));
    kept++;
    for(auto e:edges)p.basic(e,mark.count(e),false);
    for(auto &[f,x]:n){
       p.triple(line(f[0],f[1]),line(f[0],f[2]),line(f[1],f[2]));
       for(auto i:apex[f]){
          int j=(i+1)%3,k=(j+1)%3;
          p.seam(line(f[j],f[k]),line(f[i],f[j]),line(f[i],f[k]));
       }
    }
    for(auto &[f,m]:cells){
       Cost v{16,m>=2?768:0,{}};
       for(int i=0;i<4;i++)for(int j=0;j<i;j++)v.w.push_back({line(f[i],f[j]),1});
       p.opt.push_back(v);
    }
    if(!p.solve())failed++;
 }
 void next(int i,int s){
    if(i==b){verify(s);return;}
    vector<Edge> v;
    for(auto e:wall)if(e.i==i||e.j==i)v.push_back(e);
    assert(v.size()==2);
    visit(i,s,v[0],v[1]);
 }
 void visit(int i,int s,Edge current,Edge end){
    for(auto &[f,x]:n){
       for(int j=0;j<3;j++)if(f[j].a==i){
          int k=(j+1)%3,l=(j+2)%3;
          Edge a=line(f[j],f[k]),d=line(f[j],f[l]),e=line(f[k],f[l]);
          if(d==current)swap(a,d);
          if(a!=current||(!(d==end)&&mark.count(d)))continue;
          if(sig[f]+x>=3)continue;
          sig[f]++;apex[f].push_back(j);weight[e]++;
          if(d==end)next(i+1,s+1);
          else{
             mark.insert(d);visit(i,s+1,d,end);mark.erase(d);
          }
          weight[e]--;apex[f].pop_back();sig[f]--;
       }
    }
 }
 bool run(){
   next(0,0);
   return !failed;
 }
};
