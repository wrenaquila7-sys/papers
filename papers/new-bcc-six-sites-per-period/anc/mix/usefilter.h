int needVertex[5][3][2];
void setup(){
   make_topology();
   for(int i=0;i<5;i++){
      int n=0;
      for(int j=0;j<10;j++)for(int k=0;k<j;k++){
          int m=a[4*j],l=b[4*j],p=a[4*k],q=b[4*k];
          if(((1<<m)|(1<<l)|(1<<p)|(1<<q))==(31^(1<<i))){
             needVertex[i][n][0]=j;needVertex[i][n][1]=k;n++;
          }
      }
      assert(n==3);
   }
}
bool disj[5][3];
void finish(M E,M allow,M required){
   hist[4]++;
   int d[10];
   for(int k=0;k<10;k++)d[k]=dir[k][(E>>(4*k))&15];
   int force=0;
   for(int i=0;i<5;i++){
      for(int j=0;j<3;j++){
          auto [p,q]=needVertex[i][j];
          if((disj[i][j]=d[p]&&d[q]&&(d[p]<0||d[p]!=d[q]))){
             if(pop(allow&at[i])<4)return;
             if(!need(i,p).admits(allow)||!need(i,q).admits(allow))return;
             force|=1<<i;
          }
      }
   }
   hist[5]++;
   M walls=E;
   for(auto q:quad)if(!(q&~E))walls&=~q;
   if(walls==E)return;
   walls|=required;
   if(walls&~allow)return;
   for(int i=0;i<5;i++)if(walls&at[i])force|=1<<i;
   int v=0;
   for(int i=0;i<5;i++)if(pop(allow&at[i])>=3)v|=1<<i;
   if(!v||force&~v)return;
   hist[6]++;
   // E with 3 and 2 walls loses via dual as well, tested separately before classification.
   for(auto g:block)if(pop(walls&g)>2||pop(walls&g)+pop(E&g)>4)return;
   hist[7]++;
   for(auto u:cuts[wid])if(!(u&E))return;
   if(dual(E,walls,0))return;
   hist[8]++;
   for(M g:block)if(pop(g&E)>=2){
      M e=g&E;
      FOR(f,e)FOR(h,e)if(f<h){
         P2 u=dif(idx(f),idx(h));
         for(M q:block)if(q<g&&pop(q&E)>=2){
            M v=q&E;
            FOR(t,v)FOR(l,v)if(t<l&&abs(cross(u,dif(idx(t),idx(l))))>=3)return;
         }
      }
   }
   string key=code1(E);
   if(store.insert(key).second)cout<<wid<<" "<<E<<'\n';
}
