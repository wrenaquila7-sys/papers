    void compute(){
        int B=2*(bands-1),W=span+B,target=2*N-5*wlo;
        assert(n<14000&&W<=50000);
        struct Aim{int j,e,cap;};
        struct Hop{int address,price;};
        vector<vector<Aim>> test(n);
        vector<vector<Hop>> hops(n);
        for(auto &a:arcs)test[a.u].push_back({a.v,a.e,a.cap});
        for(int i=0;i<n;i++){
            auto &h=hops[i];
            for(auto [j,e,c]:adj[i])h.push_back({j*W-e,c});
            sort(h.begin(),h.end(),[](Hop a,Hop b){return a.address<b.address;});
        }
        vector<int> two(n*W),lb(n),hi(n),lo(n);
        int lam=1640000/N;
        for(int k=0;k<n;k++){
            if(k>rev[k]||adj[k].empty())continue;
            fill(two.begin(),two.end(),blocked);
            int a=target-width[k]+2*B;
            for(auto [r,g,v]:adj[k]){
                int *p=two.data()+width[r]+B-g;
                for(auto [b,c]:hops[r])p[b]=min(p[b],v+c);
            }
            for(int i=0;i<n;i++){
                const int *p=two.data()+i*W;
                int l=0,h=W-1;
                while(l<W&&p[l]==blocked)l++;
                while(h>=l&&p[h]==blocked)h--;
                int best=blocked;
                for(int j=l;j<=h;j++)best=min(best,p[j]-2*lam*j);
                hi[i]=h;lo[i]=l;
                lb[i]=best+lam*(a-2*width[i]);
            }
            for(int rep=0;rep<=(k!=rev[k]);rep++){
                for(int u=0;u<n;u++){
                    int i=rep?rev[u]:u;
                    if(lo[i]>hi[i])continue;
                    const int *p=two.data()+i*W;
                    int ci=lb[i],ai=a-width[i],l=lo[i],h=hi[i];
                    for(auto &e:test[u]){
                        int j=rep?rev[e.j]:e.j;
                        if(ci+lb[j]+2*lam*e.e>=e.cap)continue;
                        int s=ai-width[j]+e.e;
                        int f=max(l,s-hi[j]),g=min(h,s-lo[j]);
                        if(f>g)continue;
                        const int *q=two.data()+j*W;
                        int best=e.cap;
                        for(int y=f;y<=g;y++)best=min(best,p[y]+q[s-y]);
                        e.cap=best;
                    }
                }
            }
        }
        vector<int> next(n);
        for(auto& a:arcs)a.cap=test[a.u][next[a.u]++].cap;
        vector<int>freq(bands);
        int best=blocked;
        for(auto &e:arcs)if(e.c+e.cap<=goal){
            freq[e.e]++;best=min(best,e.c+e.cap);
        }
        if(best<=goal)trace(best);
        if(best==blocked)printf("  no bad walk");
        else {printf("  best %.6f active",best*double(unit)/K);for(int k:freq)printf(" %d",k);}
        printf(" sec %.2f\n",elapsed());fflush(stdout);
    }
