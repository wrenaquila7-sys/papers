struct Core {
 struct Tet{int f[4],e[6],s,b=0;bool live=true;};
 vector<Tet> t;
 int count[64*64]={},ci[64]={},q[64]={},r[96]={},forced[96]={};
 void make(){
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
    int mask=(1<<i)+(1<<j)+(1<<k);
    q[mask]=face[i][j][k];
    for(int l=k+1;l<6;l++){
       int s=mask+(1<<l);r[s]=need[i][j][k][l];
       for(int a=0;a<8;a++)if(E[i][j].m>>a&1)
       for(int b=0;b<8;b++)if(E[i][k].m>>b&1&&E[j][k].m>>(a^b)&1)
       for(int c=0;c<8;c++)if((E[i][l].m>>c & E[j][l].m>>(a^c) & E[k][l].m>>(b^c))&1){
            Tet x{{64*(s-(1<<i))+8*(a^b)+(a^c),64*(s-(1<<j))+8*b+c,
                   64*(s-(1<<k))+8*a+c,64*mask+8*a+b},
                  {48*i+8*j+a,48*i+8*k+b,48*i+8*l+c,
                   48*j+8*k+(a^b),48*j+8*l+(a^c),48*k+8*l+(b^c)},s};
            if(!r[s])continue;
            if((s&7)==7||(s&56)==56){
               int side=(s&7)==7?0:1;
               int f=x.f[side?0:3];
               int a=f/8%8,b=f%8;
               if(!a&&!b)continue;
               int w=(side?x.e[0]:x.e[2])&1;
               if(a&&b&&a!=b){
                   int p=a/2-1,q=b/2-1;
                   x.b=64+side*12+4*p+2*(q-(q>p))+w;
               }else{
                   int base=3*side;
                   if(face[base][base+1][base+2]==6)continue;
                   x.b=88+base+(!a?0:!b?1:2);
               }
               forced[x.b]++;
            }
            t.push_back(x);
            for(int f:x.f)count[f]++;
            ci[s]++;
       }
    }
  }
 }
 bool run(){
   make();
   for(int i=64;i<88;i++)if(!forced[i])return false;else r[i]=1;
   for(int j:{0,3})for(int i=0;i<3;i++){
      auto &a=E[j+int(i==2)][j+1+int(i!=0)];
      if(a.n==4){
         int b=88+j+i;
         r[b]=delta[7]==-2?2:-1;
         if(!forced[b]&&r[b]==2)return false;
      }
   }
   bool changed=true;
   while(changed){
      changed=false;
      for(auto &x:t)if(x.live){
         for(int f:x.f)if(count[f]<2){
            if(--ci[x.s]<r[x.s])return false;
            if(x.b&&--forced[x.b]<r[x.b])return false;
            for(int e:x.f)count[e]--;
            x.live=false;changed=true;break;
         }
      }
   }
   int n[64]={},d[288]={};
   for(int i=0;i<4096;i++)if(count[i])n[i/64]++;
   for(int i=0;i<64;i++)if(n[i]<q[i]||ci[i]<r[i])return false;
   for(auto &x:t)if(x.live)for(int e:x.e)d[e]++;
   for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int a=0;a<8;a++)if(E[i][j].m>>a&1)
       if(d[48*i+8*j+a]<3)return false;
   return true;
 }
};
