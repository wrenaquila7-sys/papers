    void trace(int best)const{
        auto probe=[&](const Arc& e){
            const int w=2*bands+span+5;
            vector<int> costs(w,blocked),nodes(w,-1),ev(w),eu(w),cv(w),cu(w);
            for(int k=0;k<n;k++){
                fill(costs.begin(),costs.end(),blocked);
                for(auto [r,j,c]:adj[k])for(auto [i,f,v]:adj[r])if(i==e.u){
                    int y=width[r]+2*bands-j-f;
                    if(v+c<costs[y]){costs[y]=v+c;nodes[y]=r;ev[y]=j;eu[y]=f;cv[y]=c;cu[y]=v;}
                }
                for(auto [r,j,c]:adj[k])for(auto [i,f,v]:adj[r])if(i==e.v){
                    int y=2*N-5*wlo-width[k]-width[e.u]-width[e.v]+e.e-width[r]+f+j+2*bands;
                    if(y<0||y>=w||costs[y]+v+c!=e.cap)continue;
                    auto say=[&](int i,int cost,int E){
                        printf(" (%d,%d:%d;%d %.6f)",xy[i].h,xy[i].z,mark[i],E,cost*double(unit)/K);
                    };
                    say(e.u,cu[y],eu[y]);say(nodes[y],cv[y],ev[y]);say(k,c,j);say(r,v,f);say(e.v,e.c,e.e);
                    printf("\n");fflush(stdout);return;
                }
            }
            assert(false);
        };
        for(auto &e:arcs)if(e.c+e.cap==best){probe(e);return;}
    }
