
int kk,totalN;
int len(int i){return i<kk?kk:6-kk;}
bool same(int i,int j){return (i<kk)==(j<kk);}
int match(Edge e){
    e=e.norm();
    for(int i=0;i<totalN;i++)if(E[i]==e)return i;
    return -1;
}
int orderKey(int i,Edge e){
    assert(e.a==i);
    int d=e.b-i+len(e.b)*e.x;
    if(same(i,e.b))return d>0?-1000+d:1000+d;
    assert(abs(d)<990);return -d;
}
struct Choice{M rays;vector<array<int,3>> tri;};
vector<Choice> opts[6];int ord[6];
bool ready=false;
bool getFans(){
    for(int i=0;i<6;i++){
       ord[i]=i;
       vector<pair<int,int>> rays;
       for(int e=0;e<totalN;e++)if(E[e].a==i||E[e].b==i){
          auto v=E[e].from(i);
          rays.push_back({orderKey(i,v),e});
       }
       sort(rays.begin(),rays.end());
       int g=rays.size();
       assert(g>=2&&g<=10&&rays.front().second<6&&rays.back().second<6);
       int joint[10][10];
       for(int a=0;a<g;a++)for(int b=a+1;b<g;b++){
          auto u=E[rays[a].second].from(i),v=E[rays[b].second].from(i);
          joint[a][b]=match({u.b,v.b,v.x-u.x,0});
       }
       for(int t=0;t<1<<(g-2);t++){
           Choice c{};bool ok=true;int a=0;
           for(int b=1;b<g;b++){
              if(b!=g-1&&!(t>>(b-1)&1))continue;
              if(joint[a][b]<0){ok=false;break;}
              c.tri.push_back({rays[a].second,rays[b].second,joint[a][b]});
              if(b!=g-1)c.rays|=bit(rays[b].second);
              a=b;
           }
           if(ok)opts[i].push_back(c);
       }
       if(opts[i].empty())return false;
    }
    sort(ord,ord+6,[&](int i,int j){return opts[i].size()<opts[j].size();});
    return true;
}
bool enough=false;
bool checkFans(M y,long long *z,int S){
   z[8]++;
   if(!ready){enough=getFans();ready=true;}
   if(!enough)return false;
   auto visit=[&](auto &&visit,int d,int s)->bool{
      if(d==6){
         z[10]++;
         if(dual(bit(s)-1,bit(n)-1,um,0,260)||tight(s,320))return false;
         z[9]++;
         return finishExt(s);
      }
      for(auto &a:opts[ord[d]]){
         if((a.rays&um)||pc(um|a.rays)>18)continue;
         um|=a.rays;int r=s;
         for(auto [i,j,k]:a.tri){
            assert(r<63);
            extra[r]=bit(i)|bit(j);Q[r]=extra[r]|bit(k);r++;
         }
         if(blocks()&&!pay(r)&&visit(visit,d+1,r))return true;
         um^=a.rays;
      }
      return false;
   };
   return visit(visit,0,S);
}

