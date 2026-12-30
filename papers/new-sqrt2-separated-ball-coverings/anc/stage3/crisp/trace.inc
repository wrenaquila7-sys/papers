    void traced(){
        const int B=bands-1, M=2*N-6*wlo;
        const int W=2*span+span/2+3*B+3;
        assert(n<=45000 && W<=50000 && size_t(n)*W<=10000000);
        long long m=0;
        for(auto&a:adj)m+=a.size();
        const int limit=den>5?16:den>3?32:den>2?90:den>1?192:5000;
        int floor=den>5?1:den>3?8:den>2?14:den>1?12:m>4800000?15:m>2200000?25:m>1100000?40:100;
        long long ops=den>5?350000000LL:den>3?700000000LL:den>2?1500000000LL:den>1?1300000000LL:4200000000LL;
        int budget=clamp(int(ops/max(16LL,m*max(3,W/4))),floor,limit);
        int want=max(1,min(n,budget));
        vector<int> starts(n);iota(starts.begin(),starts.end(),0);
        // Axis-aligned splits, always respecting the spoke symbol.
        auto tile=[&](int i){
            int height=xy[i].z;
            int u=width[i],q=1,r=1;
            if(want>=1800)return tuple(mark[i],u,height);
            if(extra){
                q=mark[i]==0?10:6;
                r=mark[i]==0?10:6;
            }else if(den==1&&N>=250&&m<2000000&&mark[i]==0){
                q=m>600000?12:18;r=m>600000?12:18;
            }else if(den<=3&&N>=120&&mark[i]==0){
                // Cut roughly transversally to the upper height envelope.
                int div=den==1?(m>4400000?11:15):6;
                int p=int((3LL*H*(u+wlo)+N*(H-abs(height)))*div/(2LL*N*H));
                return tuple(mark[i],p,int(height<0));
            }else if(want<=8){q=den>5?3:4;}
            else if(want<=20){q=4;r=den>5?1:2;}
            else if(want<=40){q=5;r=3;}
            else if(want<=80){q=6;r=4;}
            else if(want<=180){q=11;r=5;}
            else if(want<=400){q=15;r=7;}
            else{q=22;r=11;}
            return tuple(mark[i],u*q/span,(height+H)*r/(2*H+1));
        };
        sort(starts.begin(),starts.end(),[&](int i,int j){return tile(i)<tile(j);});
        vector<int> cuts{0};
        for(int k=1;k<n;k++)if(tile(starts[k])!=tile(starts[k-1]))cuts.push_back(k);
        cuts.push_back(n);
        printf("  groups %zu W %d",cuts.size()-1,W);fflush(stdout);
        struct Table{
            int W;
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
        Table left(n,W),right(n,W),tmp(n,W),left1(n,W),right1(n,W);
        int allbest=blocked;
        auto show=[&](int i,int j,int e,int c,int f){
            printf(" [%.4f %+.3f %d  t%.4f e%d %c %+.6f]", (width[i]+wlo)*M_PI/(2*N),double(xy[i].z)/H,mark[i],
                (width[i]+width[j]+2*wlo-2*e)*M_PI/(2*N),e,f?'A':'-',c*double(unit)/K);
        };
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
        vector<int> back(arcs.size());for(size_t l=0;l<arcs.size();l++)back[l]=arcs[l].cap;
        for(int b=0;b+1<int(cuts.size());b++){
            left.clear();tmp.clear();
            for(int m=cuts[b];m<cuts[b+1];m++)for(int h=starts[m];h>=0;h=-1)for(auto e:adj[h])
                tmp.add(e.v,B+width[h]/2-e.e,e.c,e.active);
            advance(tmp,left);left1=tmp;
            tmp.clear();right.clear();
            for(int m=cuts[b];m<cuts[b+1];m++)for(int h=starts[m];h>=0;h=-1)for(auto e:adj[h])
                tmp.add(e.v,B+(width[h]+1)/2-e.e,e.c,e.active);
            advance(tmp,right);right1=tmp;
            tmp.clear();
            advance(right,tmp);
            int best=allbest;Arc winner{};
            for(size_t l=0;l<arcs.size();l++)for(int turn=0;turn<2;turn++){
                Arc &e=arcs[l];
                int i=turn?e.v:e.u,j=turn?e.u:e.v;
                int z=M-width[i]-width[j]+e.e+5*B;
                int a=max(left.lo[i],z-tmp.hi[j]),b=min(left.hi[i],z-tmp.lo[j]);
                if(a>b)continue;
                const int *p=left.row(i),*q=tmp.row(j);
                int r=turn?back[l]:e.cap;
                if(e.active){
                    for(int h=a;h<=b;h++)r=min(r,int(unsigned(p[h])+unsigned(q[z-h])));
                }else{
                    for(int h=a;h<=b;h++){
                        int r1=int(unsigned(p[h+W])+unsigned(q[z-h]));
                        int r2=int(unsigned(p[h])+unsigned(q[z-h+W]));
                        r=min(r,min(r1,r2));
                    }
                }
                if(turn)back[l]=r;else e.cap=r;
                if(!turn&&e.cap+e.c<best){best=e.cap+e.c;winner=e;}
            }
            if(best<allbest &&best<=0){int k=cuts[b];
                allbest=best;
                auto e=winner;int i=e.u,j=e.v,z=M-width[i]-width[j]+e.e+5*B;
                printf("\n    at k%d best %.6f",k,best*double(unit)/K);show(i,j,e.e,e.c,e.active);
                auto back=[&](int &i,int &h,int &f,Table &d,Table &a){
                    int x=d.row(i)[h+f*W];
                    for(auto t:adj[i]){
                        int y=h-width[t.v]-B+t.e;
                        int g=f&&!t.active;
                        if(0<=y&&y<W&&a.row(t.v)[y+g*W]+t.c==x){
                            show(i,t.v,t.e,t.c,t.active);
                            h=y;i=t.v;f=g;return;
                        }
                    }
                    abort();
                };
                auto origin=[&](int i,int h,int f,Table &a,int bit){
                    for(auto t:adj[i])if(find(starts.begin()+cuts[b],starts.begin()+cuts[b+1],t.v)!=starts.begin()+cuts[b+1]&&B+(width[t.v]+bit)/2-t.e==h&&t.c==a.row(i)[h+f*W]&&(!f||t.active)){
                        show(i,t.v,t.e,t.c,t.active);printf(" >>%.4f %+.3f %d",xy[t.v].h*M_PI/(2*N),double(xy[t.v].z)/H,mark[t.v]);return;
                    }
                    abort();
                };
                for(int h=0;h<W;h++)if(z-h>=0&&z-h<W)for(int f=0;f<=1;f++){
                    int g=!e.active&&!f;
                    int x=left.row(i)[h+f*W]+tmp.row(j)[z-h+g*W];if(x!=e.cap)continue;
                    int y=z-h;
                    back(j,y,g,tmp,right);back(j,y,g,right,right1);origin(j,y,g,right1,1);
                    printf(" left ");back(i,h,f,left,left1);origin(i,h,f,left1,0);puts("");goto complete;
                }
                abort();
                complete:;
            }
        }
        for(size_t l=0;l<arcs.size();l++)arcs[l].cap=max(back[l],arcs[l].cap);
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
