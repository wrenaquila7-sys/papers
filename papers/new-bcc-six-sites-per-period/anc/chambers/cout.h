
    bool outer(long long *z){
       int k=kk,n0=n; totalN=n;
       assert(um==bit(6)-1);
       for(int i=0;i<k;i++)for(int j=0;j<6-k;j++){
          n=n0;
          int l=6-k;
          for(int a=0;a<=l;a++){
             int p=(j+a)%l;
             cc[a]=k+p;xx[a]=(j+a)/l;yy[a]=0;
             if(a<l)ref[id[a][a+1]]=match({k+p,k+(p+1)%l,(p+1)/l,0});
          }
          for(int a=0;a<=k;a++){
             int p=(i+k-a)%k;
             cc[l+1+a]=p;xx[l+1+a]=(i+k-a)/k;yy[l+1+a]=1;
             if(a<k){
                int q=(i+k-a-1)%k;
                ref[id[l+1+a][l+2+a]]=match({q,(q+1)%k,(q+1)/k,0});
             }
          }
          assert(xx[0]==0&&xx[7]==0&&xx[l]==1&&xx[l+1]==1);
          ref[id[0][7]]=ref[id[l][l+1]]=n;
          push(cc[0],cc[7],0,1);
          outsideN=n;
          um=baseUM=(bit(6)-1)|bit(n0);
          if(!addOK(n-1)||!blocks())continue;
          z[4]++;
          if(dual(0,bit(n)-1,um,0,56))continue;
          for(M tr:triangs){
             n=outsideN;um=baseUM;
             if(!pushout(tr))continue;
             z[5]++;
             if(dual(0,bit(n)-1,um,0,52))continue;
             for(M u=tr;;u=(u-1)&tr){
                 if(7+pc(u)>=wallLow&&7+pc(u)<=wallHigh){
                   wallLim=7+pc(u);
                   if(other(0,z,tr,u)){
                     z[11]++;
                     if(z[11]<=12)cerr<<"open "<<wallLim<<" id "<<code<<" k "<<k<<" ij "<<i<<" "<<j<<" tr "<<tr<<" u "<<u<<" "<<best<<endl;
                     return true;
                   }
                 }
                 if(!u)break;
             }
          }
       }
       return false;
    }

