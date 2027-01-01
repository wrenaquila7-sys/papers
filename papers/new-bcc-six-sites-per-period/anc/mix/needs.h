struct Demand {
   unsigned long long pairs=0;
   int s=0,t=0;
   bool admits(M G) const{
      unsigned x=((G>>s)&15)+((G>>t)&15)*16;
      return (pairs&possible[x])!=0;
   }
   static unsigned long long possible[256];
};
unsigned long long Demand::possible[256];
void demand_init(){
  for(int i=0;i<256;i++)for(int a=0;a<8;a++)if(i>>a&1)for(int b=0;b<a;b++)if(i>>b&1)Demand::possible[i]|=B(a*8+b);
}
P2 to_endpoint(int l,int i){
  int s=i==a[l]?1:-1;return {dx[l]*s,dy[l]*s};
}
void load_demand(int p,int i,M e,M q,Demand&x){
   int t=a[p*4],u=b[p*4];
   x.s=4*pnum[t][i];x.t=4*pnum[u][i];x.pairs=0;
   M h=e&block[p];if(pop(h)>2)return;
   int l[8];for(int j=0;j<8;j++)l[j]=(j<4?x.s:x.t-4)+j;
   for(int a=0;a<8;a++)if(q&B(l[a]))for(int b=0;b<a;b++)if(q&B(l[b])){
     auto [x1,y1]=to_endpoint(l[a],i);
     auto [x2,y2]=to_endpoint(l[b],i);
     P2 d={x1-x2,y1-y2};
     if(a>=4&&b<4){
        if(!h)continue;
        d.first-=dx[idx(h)];d.second-=dy[idx(h)];
     }
     if(d==P2{})continue;
     if(pop(h)==2&&!cross(d,dif(idx(h),idx(h&(h-1)))))continue;
     if(dual(e,B(l[a])|B(l[b]),0))continue;
     x.pairs|=B(8*a+b);
   }
}
