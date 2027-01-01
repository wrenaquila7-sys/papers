struct Constraint{
  int d,b,m,id[6],w[6];
};
vector<Constraint> options;
void prepare(U D,bool plus){
   options.clear();
   for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)if(weight[e(i,j)]||D&edge(i,j)){
      int k=e(i,j);
      options.push_back({4,0,1,{k},{1}});
      if(D&edge(i,j))options.push_back({4,256,1,{k},{1}});
      if(rim&edge(i,j)){
         // L^2+3/4*h^2 <=9/2
         options.push_back({9,1536,1,{k},{2}});
         options.push_back({8,1024,1,{k},{2}});
         // L^2+h^2 <= 16/3
         options.push_back({16,3072,1,{k},{3}});
      }
   }
   for(int f=0;f<128;f++)if(count_f[f]){
      int v[3],k=0;for(U t=allpairs[f];t;t&=t-1)v[k++]=countr_zero(t);
      assert(k==3);options.push_back({9,0,3,{v[0],v[1],v[2]},{1,1,1}});
      if(sig[f])for(int i=0;i<3;i++){
          int a=v[i],b=v[(i+1)%3],c=v[(i+2)%3];
          if(!((D>>b)&(D>>c)&1))continue;
          int x=low(f^(1<<(a/7))^(1<<(a%7)));
          if(opp[x][f]){
             if(plus)for(int z:{3,4,5,6,7,8})for(int u=1;u<z;u++)for(int v=1;v<z-u;v++){
                int w=z-u-v;
                options.push_back({z*z,z*u*256,3,{a,b,c},{v*w,v*u,w*u}});
             }
             options.push_back({16,2048,3,{a,b,c},{1,2,2}});
             options.push_back({9,768,3,{a,b,c},{1,1,1}});
          }
      }
   }
   for(int f:chosen){
      Constraint x{16,0,6};
      int k=0;for(U t=allpairs[f];t;t&=t-1)x.id[k]=countr_zero(t),x.w[k++]=1;
      options.push_back(x);
      if(plus&&count(chosen.begin(),chosen.end(),f)==2){
         x.b=768;options.push_back(x);
      }
   }
}
using Z=complex<double>;
int solves[81];
bool extra(Entry (&a)[7][7],U mask,int C,int B,bool plus=false){
   prepare(mask,plus);
   for(int iter=1;iter<=(plus?56:32);iter++){
      Z z[7]={},h[6][6]={};
      double c=sqrt(ceil((500./4096/27/25)*C*C*C/(B/1024.)));
      int pivot=-1;
      for(int i=0;i<6;i++)for(int j=i;j<6;j++){
         h[i][j]=Z(a[i][j].a,c*a[i][j].b);h[j][i]=conj(h[i][j]);
      }
      for(int i=0;i<6;i++){
         if(h[i][i].real()<=1e-9){pivot=i;break;}
         for(int j=i+1;j<6;j++)for(int k=i+1;k<6;k++)h[j][k]-=h[j][i]*h[i][k]/h[i][i];
      }
      if(pivot<0)return false;
      z[pivot+1]=1;
      for(int i=pivot-1;i>=0;i--)for(int j=i+1;j<=pivot;j++)z[i+1]-=h[i][j]*z[j+1]/h[i][i];
      double H=0;
      for(int i=0;i<6;i++)for(int j=i;j<6;j++)H+=a[i][j].a*(1+(i!=j))*real(conj(z[i+1])*z[j+1]);
      double best=0;int bo=-1;
      for(int i=0;i<options.size();i++){
         auto &x=options[i];double v=0;
         for(int j=0;j<x.m;j++){int h=x.id[j];v+=x.w[j]*norm(z[h/7]-z[h%7]);}
         double w=(v/H+.5*x.b/B)/x.d;
         if(w>best)best=w,bo=i;
      }
      if(bo<0||2*C*best<2.98)return false;
      auto &x=options[bo];
      int m=iter<=8?max(1,12/x.d):1;
      B+=m*x.b;C+=m*x.d;
      for(int j=0;j<x.m;j++){
         int r=x.id[j]/7-1,s=x.id[j]%7-1,w=m*x.w[j];
         if(r>=0){a[r][r].a+=w;a[r][s].a-=w;}
         a[s][s].a+=w;
      }
      Entry q[7][7];memcpy(q,a,sizeof a);
      I p=I(500)*C*C*C*1024,u=I(27)*4096*25*B;
      V t=(p+u-1)/u,v;if(t>4096)return false;
      if(minors(q,6,t,v)>0){solves[iter]++;return true;}
   }
   return false;
}
