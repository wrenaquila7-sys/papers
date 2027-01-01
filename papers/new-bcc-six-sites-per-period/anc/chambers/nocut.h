
    bool outer(M y,long long *z,int k){
       int n0=n;
       int left[4],right[4],l=6-k;
       for(int i=0;i<k;i++)left[i]=col[i];
       for(int i=0;i<l;i++)right[i]=col[7-i];
       for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)
       for(int c=0;c<l;c++)for(int d=c+1;d<l;d++){
          int L[2]={left[a],left[b]},R[2]={right[c],right[d]};
          bool open[2][2]={};
          for(int i=0;i<2;i++)for(int j=0;j<2;j++){
             open[i][j]=true;
             for(int t=0;t<n0;t++)if(E[t].a==L[i]&&E[t].b==R[j])open[i][j]=false;
          }
          if(!(open[0][0]&&open[1][1])&&!(open[0][1]&&open[1][0]))continue;
          z[4]++;n=n0;um=bit(7)-1;
          bool ok=true;
          for(auto r:{L,R})for(int x:{0,-1}){
             Edge e={r[0],r[1],x,0};e=e.norm();
             bool have=false;
             for(int i=0;i<n0;i++)if(E[i]==e){have=true;ok&=i<7;}
             if(!have){um|=bit(n);push(e.a,e.b,e.x,0);ok&=addOK(n-1);}
          }
          if(!ok||!blocks())continue;
          z[5]++;
          int nr=n;auto U=um;
          for(int u:{0,-1})for(int v:{0,1}){
              n=nr;um=U;bool pass=true;
              int labels[2][2];
              for(int i=0;i<2;i++)for(int j=0;j<2;j++){
                 int t=i==j?0:i?u:v;
                 labels[i][j]=n;
                 for(int x:{0,1}){
                    push(R[j],L[i],t+x,1);pass&=addOK(n-1);
                 }
              }
              if(!pass)continue;
              z[6]++;
              if(pay(0))continue;
              z[7]++;
              auto choose=[&](auto&&choose,int w)->bool{
                  if(w==4)return checkFans(y,z,0);
                  int i=w%2;
                  for(int j=0;j<2;j++){
                     int e=w<2?labels[i][j]:labels[j][i];
                     for(int t:{e,e+1}){
                        if(um&bit(t))continue;
                        um|=bit(t);
                        if(blocks()&&!pay(0)&&choose(choose,w+1))return true;
                        um^=bit(t);
                     }
                  }
                  return false;
              };
              if(choose(choose,0)){
                  if(++z[11]<=4)cerr<<"open "<<y<<" "<<k<<" "<<a<<b<<c<<d<<" "<<best<<endl;
                  return true;
              }
          }
       }
       return false;
    }

