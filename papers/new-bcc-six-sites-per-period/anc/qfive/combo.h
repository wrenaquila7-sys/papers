using Code=array<int,6>;
map<Code,vector<int>> part;
Code code(const Apex&a){
  Code c{};
  for(auto [f,x]:a.w)c[f]++;
  return c;
}
vector<array<int,3>> surv;
void combine(){
 sets1.push_back(Apex{});
 for(int i=0;i<sets1.size();i++)part[code(sets1[i])].push_back(i);
 for(int i=0;i<sets1.size();i++){
   auto &a=sets1[i];if(a.w.size()<4)continue;
   for(int j=0;j<sets1.size();j++){
     auto &b=sets1[j];
     if(b.w.size()>a.w.size()|| (b.w.size()==a.w.size()&&j<i))continue;
     if(a.w.size()+2*b.w.size()<10)continue;
     auto p=code(a),q=code(b);
     for(int l=0;l<5;l++)q[l]=2-p[l]-q[l];
     if(!part.count(q))continue;
     for(int k:part.at(q)){
        auto &c=sets1[k];
        if(c.w.size()>b.w.size()||(c.w.size()==b.w.size()&&k<j))continue;
        surv.push_back({i,j,k});
     }
   }
 }
 cout<<"surv "<<surv.size()<<endl;
}
