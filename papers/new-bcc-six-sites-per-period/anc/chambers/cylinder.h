
struct Circ{
 int k,l,p[6];
 vector<Edge> ep;
 int index(int i,int j,int d){
    Edge e=Edge{i,j,d,0}.norm();
    return find(ep.begin(),ep.end(),e)-ep.begin();
 }
 int len(int i){return i<k?k:l;}
 M locate(int i,int j,int d){
    int a=index(i,j,d);return a<ep.size()?bit(a):0;
 }
 M rim,mask[60],diag[60],deletes[3][1024],quads=0;
 vector<array<int,4>> points;
 bool parse(){
    if(!(cin>>k))return false;
    for(int i=0;i<k;i++)cin>>p[i];
    cin>>l;assert(k+l==6&&(k==2||k==3));
    for(int i=k;i<6;i++)cin>>p[i];
    return true;
 }
 void fill(){
    for(int j=0;j<6;j++)ep.push_back(Edge{j,(j==k-1||j==5)?j-len(j)+1:j+1,int(j==k-1||j==5),0}.norm());
    rim=bit(6)-1;
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int d=-10;d<=10;d++){
       if(abs(p[j]-p[i]+6*d)>=6)continue;
       if((i<k)==(j<k)&&abs(j-i+len(i)*d)>=len(i))continue;
       if(!locate(i,j,d))ep.push_back({i,j,d,0});
    }
    assert(ep.size()<=30);
    int c=0;
    for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j)assert((p[i]-p[j])%6);
    for(int i=0;i<6;i++)for(int L=0;L<64;L++)if(pc(L)==4&&(L>>i&1)){
       int a[4],d[6];int m=0;M g=0;bool good=true;
       FOR(t,L){
          int b=lo(t);
          d[b]=(p[i]-p[b]+65)/6-10;
          assert(0<=p[b]-p[i]+6*d[b]&&p[b]-p[i]+6*d[b]<6);
          for(int h=0;h<m;h++){
             M e=locate(a[h],b,d[b]-d[a[h]]);
             if(!e)good=false;
             g|=e;
          }
          a[m++]=b;
       }
       if(!good)continue;
       auto pos=[&](int i){return i<k?i+k*d[i]:100-i-l*d[i];};
       sort(a,a+4,[&](int i,int j){return pos(i)<pos(j);});
       M b=locate(a[0],a[2],d[a[2]]-d[a[0]])|locate(a[1],a[3],d[a[3]]-d[a[1]]);
       if(b&rim)continue;
       assert(c<60&&pc(g)==6&&pc(b)==2);
       mask[c]=g;diag[c]=b;quads|=bit(c);
       points.push_back({a[0],a[1],a[2],a[3]});c++;
    }
    M kill[30]={};
    FOR(t,quads)FOR(z,mask[lo(t)])kill[lo(z)]|=t&-t;
    for(int i=0;i<3;i++){
       deletes[i][0]=0;
       for(int x=1;x<1024;x++)deletes[i][x]=deletes[i][x&(x-1)]|kill[i*10+lo(x)];
    }
 }
 M avail(M u){M t=~u;return quads&~(deletes[0][t&1023]|deletes[1][t>>10&1023]|deletes[2][t>>20&1023]);}
 template<class F> void subsets(F call){
    M can=0;FOR(t,quads)can|=diag[lo(t)];
    M y=0;
    do{
       if(pc(y)>=12){
          M qs=avail(rim|y),a=0;
          if(pc(qs)*2>=pc(y)){
             FOR(t,qs)a|=diag[lo(t)]|(rim&mask[lo(t)]);
             if(a==(rim|y))call(y,qs);
          }
       }
       y=(y-can)&can;
    }while(y);
 }
};

