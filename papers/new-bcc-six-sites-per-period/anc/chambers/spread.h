using OrderMask=bitset<720>;
OrderMask up[6][18],down[6][18];
void yOrders(Bounds b){
   for(auto &p:up)for(auto &a:p)a.reset();
   for(auto &p:down)for(auto &a:p)a.reset();
   for(auto &a:b.hi)for(int &v:a)v*=10;
   int p[6];iota(p,p+6,0);int l=0;
   do{
      Bounds u=b;bool ok=true;
      for(int i=1;i<6;i++)if(!u.cap(p[i],p[i-1],-1)){ok=false;break;}
      if(!ok)continue;
      int k=0,pos[6];for(int i=0;i<6;i++)pos[p[i]]=i;
      bool forked=false;
       for(int i=0;i<6;i++)if(count(du[i].begin(),du[i].end(),1)>=2)forked=true;
       if(forked){
          int plus[6]={},minus[6]={};
          for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(du[i][j]>=0){
             bool higher=Y0[i][j]>0||(!Y0[i][j]&&pos[j]>pos[i]);
             if(++plus[higher?i:j]>3||++minus[higher?j:i]>3)ok=false;
          }
          if(!ok)continue;
       }
       for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int t=0;t<=du[i][j];t++,k++){
         bool higher=Y0[i][j]>0||(!Y0[i][j]&&pos[j]>pos[i]);
         int a=higher?i:j,c=higher?j:i;
         up[a][k].set(l);down[c][k].set(l);
      }
      assert(k==marks);
      l++;
   }while(next_permutation(p,p+6));
}
