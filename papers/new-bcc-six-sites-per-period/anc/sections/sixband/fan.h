struct Chain{
    vector<pair<Face,int>> v;
};
struct CheckFans{
    vector<Chain> opts[6];
    vector<int> idx;
    vector<pair<Face,int>> path;
    long long checked=0;
    U marks=0;
    void next(int i,Edge current,Edge end){
       for(auto &f:tri)for(int j=0;j<3;j++)if(f[j].a==i){
          int k=(j+1)%3,l=(j+2)%3;
          Edge x=line(f[j],f[k]),y=line(f[j],f[l]);
          if(y==current)swap(x,y);
          if(!(x==current))continue;
          bool dup=false;
          for(auto &[g,t]:path)for(int r=0;r<3;r++)if(r!=t&&line(g[t],g[r])==y)dup=true;
          if(dup)continue;
          path.push_back({f,j});
          if(y==end)opts[i].push_back({path});
          else next(i,y,end);
          path.pop_back();
       }
    }
    bool test(Fit p,int pos){
       if(pos==idx.size())return false;
       int i=idx[pos];
       for(auto &c:opts[i]){
          Fit v=p;
          for(auto &[f,j]:c.v){
             int k=(j+1)%3,l=(j+2)%3;
             Edge a=line(f[k],f[l]),x=line(f[j],f[k]),y=line(f[j],f[l]);
             v.seam(a,x,y);
             v.basic(x,true,false);
             v.basic(y,true,false);
             v.put({16,2048,{{a,1},{x,2},{y,2}}});
          }
          Fit q=v;checked++;
          if(!q.solve()&&!test(v,pos+1))return false;
       }
       return true;
    }
    bool run(Fit p,const vector<Edge>&wall){
       for(int i=0;i<6;i++){
          vector<Edge> f;
          for(auto e:wall)if(e.i==i||e.j==i)f.push_back(e);
          if(!f.empty()){
             assert(f.size()==2);next(i,f[0],f[1]);
             if(!opts[i].size())return true;
             idx.push_back(i);
          }
       }
       sort(idx.begin(),idx.end(),[&](int i,int j){return opts[i].size()<opts[j].size();});
       return test(p,0);
    }
};
