    // Add a multiple of a nonpositive constraint to the lower function.
    // The scalar used to rank the alternatives does not enter the proof.
    void improve(Matrix& V,unsigned bits,int e)const{
        if(flat)return;
        if(T[0].hi()<=rat(855,1000))bits&=32767u;
        array<int,64> tilt{};
        Z scale=T[0].v()<K*85/100?K/4:T[0].v()<K?K/2:K;
        int d=int(down(W(scale)*t[0].c[1])/unit);
        for(int j=0;j<64;j++){
            int loss=e-1+((j>>1)&1)+((j>>3)&1)-(j&1);
            tilt[j]=((j&1)?d:-d)+(loss<0?25000000:0);
        }
        for(int k=1;k<6;k++){
            if(T[k].lo()>=3*K/4)continue;
            auto v=linearize(J(3*K/4)-T[k]);
            array<int,64> g;
            int hi=INT_MIN;
            for(int j=0;j<64;j++) {
                assert(abs(v[j])<8*K);
                g[j]=int(v[j]>>(sh-21-4));
                hi=max(hi,g[j]);
            }
            if(hi<=0)continue;
            for(uint32_t z=bits;z;z&=z-1){
                auto &p=V[countr_zero(z)];
                int r=INT_MAX;
                for(int j=0;j<64;j++)r=min(r,p[j]+tilt[j]);
                int a=1,b=24;
                for(int j=0;j<64;j++)if(p[j]+tilt[j]==r&&g[j]<=0)b=0;
                if(!b)continue;
                int use=0,old=r;
                for(int step=0;step<4 && a<=b;step++){
                    int m=(a+b)/2;
                    int y=INT_MAX;
                    for(int j=0;j<64;j++)y=min(y,p[j]+tilt[j]+int((1LL*m*g[j])>>8));
                    if(y>r){r=y;use=m;}
                    bool right=true;
                    for(int j=0;j<64;j++)if(p[j]+tilt[j]+int((1LL*m*g[j])>>8)==y && g[j]<=0)right=false;
                    if(right)a=m+1;else b=m-1;
                }
                if(use && T[0].v()<K*88/100){
                    int s=*min_element(g.begin(),g.end());
                    if(s<0 && (1LL*use*(-s)>>8)>3LL*(r-old))use=0;
                }
                if(use)for(int j=0;j<64;j++)p[j]+=int((1LL*use*g[j])>>8);
            }
        }
    }
