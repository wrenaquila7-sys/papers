bool estimate(const int*wt,int A,int B){
   double m[7][14]={};
   for(int i=0;i<7;i++)m[i][7+i]=1;
   for(int k=0;k<n;k++)if(wt[k])for(int i=0;i<7;i++)for(int j=0;j<7;j++)m[i][j]+=wt[k]*row[k][i]*row[k][j];
   double det=1;
   for(int i=0;i<7;i++){
      double z=m[i][i];if(!(z>1e-10))return false;
      if(i>=5)det*=z;
      for(double &v:m[i])v/=z;
      for(int j=0;j<7;j++)if(j!=i){
         double t=m[j][i];
         for(int k=i;k<14;k++)m[j][k]-=t*m[i][k];
      }
   }
   double value=3.*B<=A?double(A-B)*(A-B):4.*A*A*A/(27.*B);
   double need=1-36.*1024*det/(125*value);
   if(!(need>0&&need<1.0))return false;
   for(int i=0;i<6;i++){
      if(!cone[i])continue;
      double E[45]={},X[45]={},Y[45]={};
      bool ok=true;
      FOR(t,cone[i]){
         int k=lo(t),d=i? -row[k][i-1]:1;
         assert(abs(d)==1);
         for(int a=0;a<7;a++){
            X[k]+=d*row[k][a]*m[a][12];
            Y[k]+=d*row[k][a]*m[a][13];
            for(int b=0;b<7;b++)E[k]+=row[k][a]*m[a][7+b]*row[k][b];
         }
         if(!(E[k]>0))ok=false;
      }
      if(!ok)continue;
      for(int x=-7;x<=7;x++)for(int y=-7;y<=7;y++)if(gcd(x,y)==1){
         double V=x*x*m[5][12]+y*y*m[6][13]+2*x*y*m[5][13];
         if(!(V>0))continue;
         bool good=true;int c[45];
         FOR(t,cone[i]){
            int k=lo(t);
            double l=X[k]*x+Y[k]*y;
            if(!(l>0&&l*l>need*V*E[k])){good=false;break;}
            double opt=l/max(1.e-15,E[k]*V-l*l);
            c[k]=int(round(clamp(opt,1.,1000000.)));
         }
         if(!good)continue;
         FOR(t,cone[i]){
            int k=lo(t),s=(i? -row[k][i-1]:1)*c[k];
            if(!exact(wt,A,B,k,s*x,s*y)){good=false;break;}
         }
         if(good)return true;
      }
   }
   return false;
}
