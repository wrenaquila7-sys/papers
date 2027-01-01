// Essential cycles of degree two on the cylinder.
bool crosses(M wall){
   if(rank!=1)return false;
   int colorOf[384],offset[384],l=0;
   auto locate=[&](int k,int c){
      int p=place(k,c);
      int u=V(dir)?V(p):H(p),d=V(dir)?V(dir):H(dir);
      int t=(u-(u%abs(d)+abs(d))%abs(d))/d;
      p-=t*dir;
      for(int v=0;v<l;v++)if(c==colorOf[v]&&p==offset[v])return pair(v,t);
      assert(l<384);colorOf[l]=c;offset[l]=p;
      return pair(l++,t);
   };
   struct Arc{int b,t;};
   vector<Arc> graph[384];
   FOR(t,wall){
      int j=lo(t);
      for(M u:{group[j],(by[j]&sel)^group[j]})if(u){
         int k=lo(u);
         auto [p,x]=locate(k,a[j].a);
         auto [q,y]=locate(k,a[j].b);
         graph[p].push_back({q,y-x});graph[q].push_back({p,x-y});
      }
   }
   int id[384],r[384],step[384],per[384];
   fill_n(id,384,-1);fill_n(per,384,0);
   for(int i=0;i<l;i++)if(id[i]<0&&graph[i].size()==2){
      int n0=0,x=i,z=0,y=-1,w=0;
      while(graph[x].size()==2&&id[x]<0){
         id[x]=i;r[x]=n0++;step[x]=z;
         auto u=graph[x][0];if(u.b==y&&u.t==-w)u=graph[x][1];
         y=x;x=u.b;w=u.t;z+=w;
      }
      if(x==i&&abs(z)==1)per[i]=z*n0;
   }
   FOR(t,sel){
      int k=lo(t);
      FOR(v,Q[k]){
        int j=lo(v);
        auto [p,x]=locate(k,a[j].a);
        auto [q,y]=locate(k,a[j].b);
        if(id[p]<0||id[p]!=id[q])continue;
        int s=per[id[p]];
        if(s&&abs(r[p]-r[q]+s*(x-step[p]-y+step[q]))>abs(s))return true;
      }
   }
   return false;
}
