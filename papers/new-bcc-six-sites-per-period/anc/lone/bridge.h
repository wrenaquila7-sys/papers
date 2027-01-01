I64 links[10];
bool bridge(Fill &p,int mask){
 for(int e=1;e<=1;e++){
   bool spare=false;
   vector<pair<int,int>> vertex;
   for(int k=3;k<6;k++){
      if(!p.H[0][k].n){spare=true;continue;}
      for(int u:D){
         if(x(u)+(mask>>(k-3)&1)!=1)continue;
         if(!p.valid_edge(0,k,u)||!p.valid_edge(e,k,u-X))continue;
         vertex.emplace_back(k,u);
      }
   }
   if(spare){links[0]++;return true;}
   if(vertex.size()<3) return false;
   links[1]++;
   vector<int> degree(vertex.size());
   vector<pair<int,int>> edges;
   int before=p.nf,old[6][6]={};
   for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)old[i][j]=p.H[i][j].n;
   for(int i=0;i<vertex.size();i++)for(int j=i+1;j<vertex.size();j++){
      auto [a,u]=vertex[i];auto [b,v]=vertex[j];if(a==b)continue;
      Simplex t{};t.add(0,0);t.add(e,X);t.add(a,u);t.add(b,v);
      p.add_tet(t);
      bool ok=!p.length(60);
      p.pop(before,old);
      if(ok){degree[i]++;degree[j]++;edges.emplace_back(i,j);}
   }
   int good=0;for(auto x:degree)good+=x>=2;
   if(good<3)return false;
 }
 return true;
}
