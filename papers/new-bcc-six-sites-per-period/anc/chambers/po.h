    bool outer(M y,long long *z,int k){
       int n0=n;
       assert(n0==7+pc(y));assert(um==bit(7)-1);
       // A wall in the complementary band joining the two boundary components.
       for(int i=0;i<k;i++)for(int j=0;j<6-k;j++){
          n=n0;
          int l=6-k;
          for(int a=0;a<=l;a++){
             int p=(j+a)%l;
             cc[a]=col[7-p];xx[a]=(j+a)/l;yy[a]=0;
             if(a<l)ref[id[a][a+1]]=idx[id[7-p][6-p]];
          }
          for(int a=0;a<=k;a++){
             int p=(i+k-a)%k;
             cc[l+1+a]=col[p];xx[l+1+a]=(i+k-a)/k;yy[l+1+a]=1;
             if(a<k){int q=(i+k-a-1)%k;ref[id[l+1+a][l+2+a]]=idx[id[q][q+1]];}
          }
          assert(xx[0]==0&&xx[7]==0&&xx[l]==1&&xx[l+1]==1);
          ref[id[0][7]]=ref[id[l][l+1]]=n;
          push(cc[0],cc[7],0,1);
          outsideN=n;
          um=baseUM=(bit(7)-1)|bit(n0);
          if(!addOK(n-1)||!blocks())continue;
          z[4]++;
          if(dual(0,bit(n)-1,um,0,72))continue;
          for(M tr:triangs){
             n=outsideN;um=baseUM;
             if(!pushout(tr))continue;
             z[5]++;
             if(dual(0,bit(n)-1,um,0,72))continue;
             for(M u=tr;;u=(u-1)&tr){
                 if(pc(u)==wallLim-8&&other(y,z,tr,u)){
                     z[11]++;
                     if(z[11]<=8)cerr<<"open "<<wallLim<<" y "<<y<<" k "<<k<<" ij "<<i<<" "<<j<<" tr "<<tr<<" u "<<u<<" "<<best<<endl;
                     return true;
                 }
                 if(!u)break;
             }
          }
       }
       return false;
    }
