long long checks[7][16],errors;
int side[5],ix[5],len[5],cover[20],freq[20];
vector<pair<Face,U>> choice;
map<Face,int> incidence;
void verify(const Fit&p,const set<Edge>&w,int R,int stars){
   if(p.q==6&&stars!=2)return;
   if(R<=12)return;
   for(auto &[f,t]:incidence)if(t&1)return;
   set<Edge> two;
   for(auto e:edges){
      int v=cover[bit(e)];
      if(w.count(e)?v!=0:(v!=2&&v!=4))return;
      if(v==4)two.insert(e);
   }
   checks[p.q][2]++;
   cells.clear();
   for(int i=0;i<choice.size();i++)cells[choice[i].first]=freq[i];
   StripFans t(5,w,p);t.twice=two;t.run();
   checks[p.q][3]+=t.tried;checks[p.q][4]+=t.kept;checks[p.q][5]+=t.failed;
   if(t.failed&&++errors<=20){
     cout<<"UNSOLVED "<<R<<" ";
     for(auto [f,k]:cells)printset(f),cout<<"*"<<k;
     cout<<" walls ";for(auto [a,b,d]:w)cout<<a<<b<<"("<<d<<") ";cout<<endl;
   }
}
void assign(int i,const Fit&p,const set<Edge>&w,int R,int stars){
   if(stars>2||R+4*((int)choice.size()-i)<=12)return;
   if(i==choice.size()){verify(p,w,R,stars);return;}
   auto [f,x]=choice[i];
   int mx=4;
   for(U m=x;m;m&=m-1)mx=min(mx,4-cover[low(m)]);
   Face g[4];
   for(int k=0;k<4;k++){
      g[k]=f;g[k].erase(g[k].begin()+k);g[k]=norm(g[k]);
      mx=min(mx,6-incidence[g[k]]);
   }
   for(int h=p.q==6?2:1;h<=mx;h+=p.q==6?2:1){
      freq[i]=h;
      for(auto &u:g)incidence[u]+=h;
      for(U m=x;m;m&=m-1)cover[low(m)]+=h;
      assign(i+1,p,w,R+h,stars+(popcount(x)==3?h:0));
      for(auto &u:g)incidence[u]-=h;
      for(U m=x;m;m&=m-1)cover[low(m)]-=h;
   }
}
pair<int,int> ord(Vertex x){int s=side[x.a];return {s,s*(ix[x.a]+x.d*len[x.a])};}
void trysets(U mask,U must,const Fit&p,const set<Edge>&w,U all=0){
    if(!mask){
       if(popcount(all|must)!=edges.size())return;
       checks[p.q][1]++;incidence.clear();
       assign(0,p,w,0,0);return;
    }
    int i=low(mask);
    auto use=[&](U x){
        if(x&must)return;
        choice.push_back({Q[i],x});trysets(mask^(1<<i),must,p,w,all|x);choice.pop_back();
    };
    Face f=Q[i];
    auto pairmask=[&](int i,int j){return 1U<<bit(line(f[i],f[j]));};
    if(p.q==6&&f[3].a==4){
       U star=0;for(int j=0;j<3;j++){
          star|=pairmask(3,j);
          use(pairmask(3,j)|pairmask((j+1)%3,(j+2)%3));
       }
       use(star);
    }else{
       sort(f.begin(),f.end(),[&](Vertex x,Vertex y){return ord(x)<ord(y);});
       use(pairmask(0,2)|pairmask(1,3));
    }
}
void refine(U mask,U must,const Fit&p,const set<Edge>&w,Face a,Face b){
    checks[p.q][0]++;
    if(p.q==6)assert(popcount(mask)==5&&edges.size()==15);
    for(int s:{1,-1}){
       auto f=s==1?a:b;int m=f.size();
       for(int i=0;i<m;i++){
          int k=f[i].a;side[k]=s;ix[k]=i-m*f[i].d;len[k]=m;
       }
    }
    for(auto e:edges){
       auto [i,j,d]=e;
       if(p.q==6&&j==4)continue;
       if(side[i]==side[j]&&abs(ord({i,0}).second-ord({j,d}).second)>=len[i])return;
    }
    trysets(mask,must,p,w);
}
