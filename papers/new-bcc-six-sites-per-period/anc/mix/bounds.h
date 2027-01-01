  int clique_cap(M c,M dd){
      M x=c&~dd;
      int k=pop(x);
      if(k<3)return 4-k;
      if(k>3)return 1;
      // Three surviving edges are a tree or triangle.
      for(M g:at)if((g&c)&&!(g&x))return 2;
      return 1;
  }
  bool narrow(M &possible){
      int base[40]={};
      FOR(f,U)base[idx(f)]=4+4*int(!!(wall&f));
      for(int i=0;i<5;i++)if(S[i])
         for(M f:faces)if(pop(f&S[i])==2)base[idx(f&~S[i])]++;
      for(;;){
         M hi=U|possible;
         int n[40];copy(base,base+40,n);
         int m[5]={};
         int total=0;
         for(M c:cliques){
            int k=clique_cap(c,hi);
            int i=0;while(c&at[i])i++;
            m[i]+=k;total+=k;
            FOR(f,c)n[idx(f)]+=k;
         }
         if(!total||seams+total<28)return false;
         M prev=possible;
         FOR(f,E){
            int h=n[idx(f)];
            if(h<3)return false;
            if(h<6){
               if(f&U)return false;
               possible&=~f;
            }
         }
         int r=pop(E)+pop(U)+vert-5-seams;
         int minR=max({r,1,28-seams}),maxR=min(total,r+pop(possible));
         if(minR>maxR)return false;
         for(int i=0;i<5;i++){
            int h=4-4*v[i]-2*(pop(E&at[i])-pop(wall&at[i]));
            if(minR+h-2*pop(possible&at[i])>m[i]||maxR+h<0)return false;
         }
         if(possible==prev)return true;
      }
  }
