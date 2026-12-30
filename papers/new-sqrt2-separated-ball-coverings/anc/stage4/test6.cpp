#define main engine_main
#include SOURCE
#undef main
using ll=long long;
constexpr ll big=1LL<<51;
using Item=array<int,4>;
int caps=0,neg=0,zero=0,active=0,plain=0,half_ct=0,must=0,angles=0,grouped=0;
void check(int mode,int divi,int end,int poison){
    int n=120,h=7;
    int center=n/DEG;
    N0=30;
    mt19937 rng(31415+mode*100+end*5);
    vector<Corners> lookup;
    for(int i=0;i<8;i++)lookup.emplace_back(i-1);
    BoxList rows;
    Options opts;
    for(int i=0;i<(mode==12?23:9);i++){
      int u=center+int(rng()%3)-1,v=center+int(rng()%3)-1;
      int x=int(rng()%4)-2,y=int(rng()%4)-2,e=rng()%5;
      if(i<4)u=v=center,x=y=0,e=i;
      U labels=1|(1u<<16);
      if(i>=3&&i<7)labels|=1u<<(rng()%16);
      if(mode==1)labels=1u<<16;
      rows.push_back({u,v,x,y,u+v+1-e,labels});
      for(int k=0;k<17;k++)if(labels>>k&1){
        Costs c;
        for(int& t:c){
           t=int(rng()%25000001)-10800000;
           if(mode==0)t=0;
           if(mode==1)t=-149999999;
           if(mode==2)t=k==16?-19999999:135000001;
           if(mode==3)t=k==16?13000000:-146000000;
           if(mode==4)t=141000000;
           if(mode==5)t=k==16?7100021:-(DEG-1)*7100021;
           if(mode==6)t=k==16?-8111111:(DEG-1)*8111111;
           if(mode==7)t=int(rng()%299999999)-149999999;
        }
        Bits mask=lookup[e].all;
        if(mode>6)mask&=Bits(rng())<<32|rng();
        if(mode==13)mask&=1ULL<<(rng()%lookup[e].list.size());
        opts.push_back({i,k,c,{mask,mask}});
        for(int j=0;j<64;j++)assert(opts[opts.size()-1].c[j]<=c[j]);
      }
    }
    Walks w(n,h,divi,end,0);
    w.scan<true>(rows,opts,lookup);
    w.link();
    // Compare to vertices reconstructed directly from physical integer coordinates.
    map<array<int,3>,int> ids;
    for(int i=0;i<(int)w.V.size();i++){
       auto v=w.V[i];assert(ids.emplace(array<int,3>{v.w,v.z,v.m},i).second);
    }
    auto vertex=[&](int i,int z,int m,bool flip){
        z=int(round(double(z)/divi));
        if(flip){z=-z;m=m/2+2*(m%2);}
        return ids.at({i,z,m});
    };
    map<Item,int> want,got;
    for(auto m:w.directed){
       Item key{m.i,m.j,w.E[m.id/2].g,m.on};
       assert(got.emplace(key,m.c).second);
    }
    struct Point{Item key;int cost,idx,bit,isHalf;};
    vector<Point> pp;
    for(int q=0;q<(int)opts.size();q++){
       auto& o=opts[q];auto r=rows[o.row];
       auto& lut=lookup[r.i+r.j+1-r.t].list;
       for(int i=2*r.i;i<=2*r.i+2;i++)
       for(int j=2*r.j;j<=2*r.j+2;j++)
       for(int loss=0;loss<=6;loss++){
           int g=i+j-2*(r.t+loss);
           if(g<0||g>2)continue;
           int fractional=(i|j|g)&1;
           if(loss&&fractional)continue;
           int x=i-2*r.i,y=j-2*r.j;
           for(int a=0;a<2;a++)for(int b=0;b<2;b++){
             int bit=-1;
             for(int l=0;l<(int)lut.size();l++)if(lut[l].x==x&&lut[l].y==y&&lut[l].z==a&&lut[l].w==b&&lut[l].e==loss){
                 assert(bit<0);bit=l;
             }
             assert(bit>=0);
             angles++;
             if(!(o.live[end]>>bit&1))continue;
             int k=32*end+4*a+16*b;
             int lo=k+g/2+2*(x/2)+8*(y/2),hi=lo+(g&1)+2*(i&1)+8*(j&1);
             int value=int(floor(0.5*(o.c[lo]+o.c[hi])));
             for(int flip:{0,1}){
               int s=vertex(i,r.u+a,o.label%16/4,flip),t=vertex(j,r.v+b,o.label%4,flip);
               Item key{s,t,loss,o.label!=16};
               if(!flip)pp.push_back({key,value,q,bit,fractional});
               for(int d:{0,1}){
                  swap(key[0],key[1]);
                  auto [pos,fresh]=want.emplace(key,value);
                  pos->second=min(pos->second,value);
               }
             }
           }
       }
    }
    assert(got==want);
    // Ordinary full-resource DP. Each directed step pays just
    // destination width minus loss. No grouping of the start.
    int count=w.V.size(),small=INT_MAX,large=INT_MIN;
    struct Step{int j,d,c,on;};
    vector<vector<Step>> arcs(count);
    for(auto [key,c]:want){
        auto [i,j,g,on]=key;
        int d=w.V[j].w-g;
        small=min(small,d);large=max(large,d);
        arcs[i].push_back({j,d,c,on});
    }
    int width=DEG*(large-small)+1;
    map<Item,ll> exact;
    vector<ll> f(count*2*width),r(f);
    for(int start=0;start<count;start++){
        fill(f.begin(),f.end(),big);
        f[start*2*width]=0;
        for(int j=0;j<DEG-1;j++){
           fill(r.begin(),r.end(),big);
           for(int i=0;i<count;i++)for(int hit:{0,1})for(int d=0;d<=j*(large-small);d++){
              ll a=f[(2*i+hit)*width+d];
              if(a==big)continue;
              for(auto e:arcs[i]){
                 auto& z=r[(2*e.j+(e.on|hit))*width+d+e.d-small];
                 z=min(z,a+e.c);
              }
           }
           f.swap(r);
        }
        for(auto [key,c]:want)if(key[1]==start){
            auto [i,k,g,on]=key;
            int need=2*n-w.V[k].w+g-(DEG-1)*small;
            ll v=big;
            if(0<=need&&need<width)for(int h=1-on;h<=1;h++)v=min(v,f[(2*i+h)*width+need]);
            exact[key]=v;
        }
    }
#if DEG==4
    w.four();
#else
    w.six();
#endif
    for(auto& e:w.E){
       ll v=exact.at({e.a,e.b,e.g,e.on});
       caps++;
       if(v+e.c<=0){
           if(e.on)active++;else plain++;
           if(e.c+v<0)neg++;else zero++;
           if(poison==1)e.rest=1-e.c;
           if(e.rest>v){
              fprintf(stderr,"REJECT necessary return, got %d allowed %lld mode %d\n",e.rest,v,mode);
              exit(4);
           }
           if(e.rest<v)grouped++;
       }
#if DEG==4
       assert(e.rest==min<ll>(v,inf));
#endif
    }
    w.scan<false>(rows,opts,lookup);
    for(auto [key,c,i,b,half]:pp){
       if(exact.at(key)+c>0)continue;
       must++;
       if(half){
          half_ct++;
          if(poison==2)opts[i].live[end]&=~(1ULL<<b);
       }
       if(!(opts[i].live[end]>>b&1)){
          fprintf(stderr,"REJECT necessary corner, mode %d half %d bit %d\n",mode,half,b);exit(5);
       }
    }
}
int main(int argc,char** argv){
   int poison=argc==1?0:atoi(argv[1]);
   Options store;
   vector<int> ids;
   for(int j=0;j<142781;j++){
      Bits active=(j%8!=2);
      store.push_back({j,j%17,Costs{},{active,0}});
      if(active)ids.push_back(j);
   }
   for(int step=2;step<8;step++){
      store.thin();
      assert(store.size()==ids.size());
      for(int i=0;i<(int)ids.size();i++){
         assert(store[i].row==ids[i]);
         store[i].live[0]=ids[i]%step!=0;
      }
      erase_if(ids,[step](int x){return x%step==0;});
   }
   for(int div:{1,2,7})for(int end:{0,1})for(int k=0;k<14;k++)check(k,div,end,poison);
   assert(neg&&zero&&plain&&active&&half_ct);
   printf("PASS %d caps, %d strict, %d ties, %d marked, %d unmarked necessary, %d looser, %d angles, %d essential corners including %d half\n",caps,neg,zero,active,plain,grouped,angles,must,half_ct);
}
