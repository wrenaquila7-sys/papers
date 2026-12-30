    // Store cost minima on three-step and two-step paths with a common
    // source group. Split the source width into integral halves.
    // Both omit the terminal width.
    void compute(){
        const int B=bands-1, M=2*N-6*wlo;
        const int W=2*span+span/2+3*B+3;
        assert(n<=45000 && W<=50000 && size_t(n)*W<=10000000);
        long long m=0;
        for(auto&a:adj)m+=a.size();
        const int limit=den>4?1:den>2?5:den>1?16:2000;
        int budget=int(min(200000000LL/max(1LL,m*max(3,W/4)),1LL*limit));
        int want=max(1,min(n,budget));
        // Contiguous batches of start vertices. Both ends of the split
        // are taken from the same batch. Different batches are disjoint.
        int pack=(n+want-1)/want;
        printf("  groups %d W %d", (n+pack-1)/pack,W);fflush(stdout);
        struct Table{
            const int W;
            vector<int> d,lo,hi;
            Table(int n,int w):W(w),d(2*W*n),lo(n),hi(n){}
            int *row(int j){return &d[(2*W)*j];}
            void clear(){
                fill(d.begin(),d.end(),blocked);fill(lo.begin(),lo.end(),W);fill(hi.begin(),hi.end(),-1);
            }
            void see(int i,int l,int r){
                assert(l>=0&&r<W&&l<=r);
                lo[i]=min(lo[i],l);hi[i]=max(hi[i],r);
            }
            void add(int i,int p,int c,int f){
                see(i,p,p);
                int *r=row(i)+p;
                *r=min(*r,c);
                if(f)r[W]=min(r[W],c);
            }
        };
        Table left(n,W),right(n,W),tmp(n,W);
        auto advance=[&](Table& a,Table& b){
            for(int i=0;i<n;i++){
                int lo=a.lo[i],hi=a.hi[i];
                if(lo>hi)continue;
                const int *u=a.row(i)+lo;
                for(auto v:adj[i]){
                    int off=width[i]+B-v.e;
                    b.see(v.v,lo+off,hi+off);
                    int *r=b.row(v.v)+lo+off;
                    const int *s=v.active?u:u+W;
                    for(int j=0;j<=hi-lo;j++){
                        r[j]=min(r[j],int(unsigned(u[j])+unsigned(v.c)));
                        r[j+W]=min(r[j+W],int(unsigned(s[j])+unsigned(v.c)));
                    }
                }
            }
        };
        for(auto &e:arcs)assert(abs(e.c)<150000000);
        for(int k=0;k<n;k+=pack){
            left.clear();tmp.clear();
            for(int h=k;h<min(n,k+pack);h++)for(auto e:adj[h])
                tmp.add(e.v,B+width[h]/2-e.e,e.c,e.active);
            advance(tmp,left);
            tmp.clear();right.clear();
            for(int h=k;h<min(n,k+pack);h++)for(auto e:adj[h])
                tmp.add(e.v,B+(width[h]+1)/2-e.e,e.c,e.active);
            advance(tmp,right);
            tmp.clear();
            advance(right,tmp);
            for(auto &e:arcs){
                int i=e.u,j=e.v;
                int z=M-width[i]-width[j]+e.e+5*B;
                int a=max(left.lo[i],z-tmp.hi[j]),b=min(left.hi[i],z-tmp.lo[j]);
                if(a>b)continue;
                const int *p=left.row(i),*q=tmp.row(j);
                int r=e.cap;
                if(e.active){
                    for(int h=a;h<=b;h++)r=min(r,int(unsigned(p[h])+unsigned(q[z-h])));
                }else{
                    for(int h=a;h<=b;h++){
                        int r1=int(unsigned(p[h+W])+unsigned(q[z-h]));
                        int r2=int(unsigned(p[h])+unsigned(q[z-h+W]));
                        r=min(r,min(r1,r2));
                    }
                }
                e.cap=r;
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
