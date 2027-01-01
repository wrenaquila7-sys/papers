bool filter(const Match&a,const Match&b,const Shape&c,int q2,int q3,int q0,int q1,int r){
    Graph g;
    g.add(0,1,U);g.add(0,2,a.v);g.add(1,2,a.w);
    g.add(0,3,b.v);g.add(1,3,b.w);g.add(2,3,c);
    int p=g.test.size();
    for(int i=0;i<a.q;i++)g.face(a.a[i],g.offset[1]+a.b[i],g.offset[2]+a.c[i]);
    g.pack(p,q2,9);
    p=g.test.size();
    for(int i=0;i<b.q;i++)g.face(b.a[i],g.offset[3]+b.b[i],g.offset[4]+b.c[i]);
    g.pack(p,q3,9);
    for(int i=1;i<=2;i++){
       p=g.test.size();
       for(int j=0;j<g.edge[i].n;j++)for(int k=0;k<g.edge[i+2].n;k++){
          auto d=g.edge[i+2][k]-g.edge[i][j];
          for(int m=0;m<c.n;m++)if(d==c[m])g.face(g.offset[i]+j,g.offset[i+2]+k,g.offset[5]+m);
       }
       g.pack(p,i==1?q0:q1,9);
    }
    p=g.test.size();
    for(int i=0;i<a.q;i++)for(int j=0;j<b.q;j++)if(a.a[i]==b.a[j]){
       int d=b.v[b.b[j]]-a.v[a.b[i]];
       for(int k=0;k<c.n;k++)if(c[k]==d){
          g.tet(a.a[i],g.offset[1]+a.b[i],g.offset[2]+a.c[i],g.offset[3]+b.b[j],g.offset[4]+b.c[j],g.offset[5]+k);
       }
    }
    g.pack(p,r,16);
    return !g.bad(12);
}
