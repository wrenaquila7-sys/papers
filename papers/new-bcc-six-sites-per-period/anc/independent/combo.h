using Code=array<int,6>;
map<Code,vector<int>> part;
Code code(const Apex&a){
  Code c{};
  for(auto [f,x]:a.w)c[f]++;
  return c;
}
long long combos[8];
vector<array<int,3>> surv;
void combine(){
 sets1.push_back(Apex{});
 for(int i=0;i<sets1.size();i++)part[code(sets1[i])].push_back(i);
 for(int i=0;i<sets1.size();i++){
   auto &a=sets1[i];if(a.w.size()<4)continue;
   for(int j=0;j<sets1.size();j++){
     auto &b=sets1[j];
     if(b.w.size()>a.w.size()|| (b.w.size()==a.w.size()&&j<i))continue;
     if(a.w.size()+2*b.w.size()<12)continue;
     auto p=code(a),q=code(b);
     for(int l=0;l<6;l++)q[l]=2-p[l]-q[l];
     if(!part.count(q))continue;
     for(int k:part.at(q)){
        auto &c=sets1[k];
        if(c.w.size()>b.w.size()||(c.w.size()==b.w.size()&&k<j))continue;
        combos[0]++;
        auto g=base();
        a.apply(g,3);b.apply(g,4);if(c.w.size())c.apply(g,5);
        if(g.bad())continue;combos[1]++;
        if(Extended(g).extra(400))continue;combos[2]++;
        surv.push_back({i,j,k});
        if(combos[2]<=4){
           for(auto t:{a,b,c}) {
              cout<<"[";
              for(auto [f,x]:t.w) cout<<f<<"@"<<x<<" ";
              cout<<"]";
           }
           cout<<endl;
        }
     }
   }
 }
 cout<<"surv ";for(auto h:combos)cout<<h<<" ";cout<<double(clock())/CLOCKS_PER_SEC<<endl;
}
