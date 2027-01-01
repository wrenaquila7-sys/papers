bool side(int a,int b,Bounds &box,int todo){
   if(!todo)return true;
   int i=countr_zero(unsigned(todo)),k=i/2,j=i&1;
   int more=todo^(1<<i);
   // j=0 asks for a negative, j=1 for a positive
   FOR(t,picked[k]){
      auto e=edge[lo(t)].from(k);if(j)e=e.rev();
      int u=e.a,v=e.b,r=-1-10000*(a*e.x+b*e.y);
      if(box.hi[u][v]<=r)return side(a,b,box,more);
      if(box.hi[v][u]+r<0)continue;
      Bounds tmp=box;if(tmp.cap(u,v,r)&&side(a,b,tmp,more))return true;
   }
   return false;
}
bool direction(int a,int b,int lim,int top){
   Bounds x;x.reset();
   for(int t=0;t<n;t++){
      auto e=edge[t];int r=10000*(a*e.x+b*e.y);
      int w=t>=marks?top:(a==0&&du[e.a][e.b]?190:lim);
      int u=e.a,v=e.b;
      if(!x.cap(u,v,w*10-r)||!x.cap(v,u,w*10+r))return false;
   }
   return side(a,b,x,4095);
}
bool signs(){
   if(!direction(0,1,483,607))return false;
   if(!direction(1,0,597,893))return false;
   for(int a=1;a<=3;a++)for(int b=-3;b<=3;b++)if(b&&gcd(a,b)==1){
      int t=a*545+(2*abs(b)+a)*242,u=a*840+(2*abs(b)+a)*304;
      if(!direction(a,b,t,u))return false;
   }
   return true;
}
