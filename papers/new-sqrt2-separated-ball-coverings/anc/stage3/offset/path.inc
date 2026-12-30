    void compute(){
        int B=2*(bands-1),W=span+B,target=2*N-shiftQ(N)-4*wlo;
        assert(n<45000&&W<=30000&&size_t(n)*W<60000000);
        struct Pair {int any=blocked,active=blocked,tag=-1;};
        vector<Pair> two(size_t(n)*W);
        // k-i-j-r-k. All choices of i->j are tested for each k.
        // A path k-r-j stores width[r]-loss(kr)-loss(rj)+B.
        for(int k=0;k<n;k++){
            if(k>rev[k]||adj[k].empty())continue;
            for(auto a:adj[k]){
                int y=width[a.v]+B-a.e;
                for(auto b:adj[a.v]){
                    Pair& p=two[b.v*W+y-b.e];
                    if(p.tag!=k)p={blocked,blocked,k};
                    int c=a.c+b.c;
                    p.any=min(p.any,c);
                    if(a.active||b.active)p.active=min(p.active,c);
                }
            }
            for(auto a:adj[k]){
                int y=target-width[k]-width[a.v]+a.e+B;
                for(auto b:adj[a.v]){
                    int z=y-width[b.v]+b.e;
                    if(z<0||z>=W)continue;
                    auto &p=two[b.v*W+z];
                    if(p.tag!=k)continue;
                    int c=a.active||b.active?p.any:p.active;
                    if(c==blocked)continue;
                    auto &edge=arcs[b.arc];
                    edge.cap=min(edge.cap,c+a.c);
                }
            }
        }
        vector<int>freq(bands);
        int best=blocked;int active=0,passive=0;
        for(auto &e:arcs)if(e.c+e.cap<=goal){
            freq[e.e]++;best=min(best,e.c+e.cap);
            if(e.active)active++;else passive++;
        }
        if(best==blocked)printf("  no bad walk");
        else {printf("  best %.6f marked %d unmarked %d byE",best*double(unit)/K,active,passive);for(int k:freq)printf(" %d",k);}
        printf(" sec %.2f\n",elapsed());fflush(stdout);
    }
