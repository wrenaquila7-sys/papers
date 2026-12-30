    // A node at the cut contributes floor(width/2) to each half and
    // its parity once at the join. Subdivide the possible cut nodes.
    void branch(){
        const int B=bands-1,M=2*N-6*wlo,W=2*span+span/2+3*B+3;
        assert(n<=45000&&W<=50000&&size_t(n)*W<=12000000);
        struct Table{
            int W;
            vector<int> d,lo,hi,dirty;
            Table(int n,int w):W(w),d(2*W*n,blocked),lo(n,W),hi(n,-1){}
            int *row(int j){return d.data()+j*(2*W);}
            void clear(){
                for(int i:dirty){
                    int *r=row(i);
                    fill(r+lo[i],r+hi[i]+1,blocked);
                    fill(r+W+lo[i],r+W+hi[i]+1,blocked);
                    lo[i]=W;hi[i]=-1;
                }
                dirty.clear();
            }
            void see(int i,int l,int h){
                assert(l>=0&&l<=h&&h<W);
                if(hi[i]<0)dirty.push_back(i);
                lo[i]=min(lo[i],l);hi[i]=max(hi[i],h);
            }
            void add(int i,int q,int c,int f){
                see(i,q,q);
                int *r=row(i)+q;r[0]=min(r[0],c);if(f)r[W]=min(r[W],c);
            }
        };
        struct Hop{uint16_t i,j;int arc;};
        using Path=vector<Hop>;
        Path all;
        long long m=0;
        for(auto&a:adj)m+=a.size();
        all.reserve(m);
        for(int i=0;i<n;i++)for(auto e:adj[i]){
            assert(abs(e.c)<150000000);
            all.push_back({uint16_t(i),uint16_t(e.v),e.arc});
        }
        // In each path, position p has p preceding edges when numbered from zero.
        vector<array<int,6>> totals(arcs.size(),array<int,6>{1,1,1,1,1,1});
        Table a(n,W),b(n,W),c(n,W),d(n,W),f(n,W);
        auto forward=[&](Table& u,Table& v,const Path& edges){
            for(auto [i,j,t]:edges){
                int l=u.lo[i],h=u.hi[i];if(l>h)continue;
                auto &e=arcs[t];
                int k=width[i]+B-e.e;
                v.see(j,l+k,h+k);
                const int *r=u.row(i)+l,*s=e.active?r:r+W;
                int *p=v.row(j)+l+k;
                for(int x=0;x<=h-l;x++){
                    p[x]=min(p[x],int(unsigned(r[x])+unsigned(e.c)));
                    p[x+W]=min(p[x+W],int(unsigned(s[x])+unsigned(e.c)));
                }
            }
        };
        auto save=[&](Hop h,int j,int cost){
            auto& e=arcs[h.arc];
            auto& r=totals[h.arc];
            if(h.i==e.u&&h.j==e.v)r[j]=min(r[j],cost);
            if(h.i==e.v&&h.j==e.u)r[j+3]=min(r[j+3],cost);
        };
        // Pull a completion cost one edge back. When a path up to a
        // position cannot be part of a passing walk, it may be ignored.
        auto pull=[&](Table& u,Table& v,Table& out,const Path& edges,
                    Path& live,int pos,int parity,bool leaf){
            for(Hop h:edges){
                const auto [i,j,t]=h;
                if(u.hi[i]<0||v.hi[j]<0)continue;
                auto& e=arcs[t];
                int k=width[i]+B-e.e;
                int target=pos==2?M+6*B-width[j]-parity:0;
                // v holds suffix prices, reversed about target at the middle.
                int l=max(u.lo[i],(pos==2?target-v.hi[j]:v.lo[j])-k);
                int r=min(u.hi[i],(pos==2?target-v.lo[j]:v.hi[j])-k);
                if(l>r)continue;
                const int *p=u.row(i),*q=v.row(j);
                int best=blocked;
                auto scan=[&](auto middle){
                    if(e.active){
                        for(int x=l;x<=r;x++){
                            int y=middle?target-x-k:x+k;
                            best=min(best,int(unsigned(p[x])+unsigned(q[y])));
                        }
                    }else{
                        for(int x=l;x<=r;x++){
                            int y=middle?target-x-k:x+k;
                            int s=int(unsigned(p[x+W])+unsigned(q[y]));
                            int z=int(unsigned(p[x])+unsigned(q[y+W]));
                            best=min(best,min(s,z));
                        }
                    }
                };
                if(pos==2)scan(true);else scan(false);
                int total=best+e.c;
                if(total>0)continue;
                if(leaf)save(h,pos,total);
                else live.push_back(h);
                out.see(i,l,r);
                int *dst=out.row(i);
                const int *qa=e.active?q:q+W;
                auto put=[&](auto middle){
                    for(int x=l;x<=r;x++){
                        int y=middle?target-x-k:x+k;
                        dst[x]=min(dst[x],int(unsigned(q[y])+unsigned(e.c)));
                        dst[x+W]=min(dst[x+W],int(unsigned(qa[y])+unsigned(e.c)));
                    }
                };
                if(pos==2)put(true);else put(false);
            }
        };
        long long work=0,leaves=0,groups=0;
        int depthmax=0;
        // The quota controls only the size of the terminal partition.
        int levels=15;
        long long units=m>1400000?115:m>500000?250:m>150000?550:1750;
        long long budget=max(1LL,m)*units;
        if(N>=250&&count(mark.begin(),mark.end(),0)*2>n)budget*=3;
        vector<int> order(n),id(n);
        iota(order.begin(),order.end(),0);
        sort(order.begin(),order.end(),[&](int i,int j){return mark[i]<mark[j];});
        auto visit=[&](auto&& rec,int l,int r,const Path& one,const Path& two,const Path& three,int dep,long long quota)->void{
            if(l==r||one.empty()||two.empty()||three.empty())return;
            depthmax=max(depthmax,dep);groups++;
            int parity=0,mnW=INT_MAX,mxW=INT_MIN,mnZ=INT_MAX,mxZ=INT_MIN;
            for(int q=l;q<r;q++){
                int i=order[q];id[i]=q;parity|=1<<(width[i]&1);
                mnW=min(mnW,width[i]);mxW=max(mxW,width[i]);
                mnZ=min(mnZ,xy[i].z);mxZ=max(mxZ,xy[i].z);
            }
            long long count=one.size()+two.size()+three.size();
            work+=count;
            bool leaf=r==l+1||dep>=levels||(dep>=1&&quota<3*count);
            if(leaf)leaves++;
            a.clear();b.clear();c.clear();d.clear();f.clear();
            for(auto [i,j,t]:one){
                if(id[i]<l||id[i]>=r||order[id[i]]!=i)continue;
                auto& e=arcs[t];
                a.add(j,width[i]/2+B-e.e,e.c,e.active);
            }
            forward(a,b,two);forward(b,c,three);
            Path x,y,z;
            // For either parity, at least one matching cut in the
            // group is sufficient for retention.
            for(int p=0;p<2;p++)if(parity>>p&1)
                pull(b,c,d,three,z,2,p,leaf);
            if(d.dirty.empty())return;
            pull(a,d,f,two,y,1,0,leaf);
            if(f.dirty.empty())return;
            for(Hop h:one){
                const auto [i,j,t]=h;
                if(id[i]<l||id[i]>=r||order[id[i]]!=i)continue;
                auto& e=arcs[t];
                int k=width[i]/2+B-e.e;
                int s=f.row(j)[k+(e.active?0:W)]+e.c;
                if(s<=0){
                    if(leaf)save(h,0,s);
                    else x.push_back(h);
                }
            }
            if(leaf||x.empty())return;
            if(parity==3){
                // Remove duplicates caused by the two terminal sums.
                auto cmp=[](Hop u,Hop v){return tie(u.i,u.j,u.arc)<tie(v.i,v.j,v.arc);};
                sort(z.begin(),z.end(),cmp);
                z.erase(unique(z.begin(),z.end(),[](Hop u,Hop v){return u.i==v.i&&u.j==v.j&&u.arc==v.arc;}),z.end());
            }
            int mid=l+(r-l)/2;
            bool horiz=3LL*(mxW-mnW)*H>1LL*(mxZ-mnZ)*N;
            auto cmp=[&](int i,int j){
                if(horiz)return tie(width[i],xy[i].z)<tie(width[j],xy[j].z);
                return tie(xy[i].z,width[i])<tie(xy[j].z,width[j]);
            };
            nth_element(order.begin()+l,order.begin()+mid,order.begin()+r,cmp);
            rec(rec,l,mid,x,y,z,dep+1,(quota-count)/2);
            rec(rec,mid,r,x,y,z,dep+1,(quota-count)/2);
        };
        for(int l=0,r;l<n;l=r){
            r=l+1;while(r<n&&mark[order[r]]==mark[order[l]])r++;
            visit(visit,l,r,all,all,all,0,budget/4);
        }
        int diagnostic=blocked;
        for(size_t h=0;h<arcs.size();h++){
            int value=*max_element(totals[h].begin(),totals[h].end());
            arcs[h].cap=value-arcs[h].c;
            diagnostic=min(diagnostic,value);
        }
        printf("  groups %lld leaves %lld depth %d work %lld W %d",groups,leaves,depthmax,work,W);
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
