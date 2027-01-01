// For AB,CD and their complementary pair EF, determine admissible normals of EF.
Edge& edge(int a,int b){return E[min(a,b)][max(a,b)];}
int normals(int i){return i?1<<i:0x54;}
int orth[8][8],allowed[6][6];
int permuted[256][8];
void setup(){
 for(int a=1;a<8;a++)for(int b=1;b<8;b++)if(a!=b){
    for(int v=1;v<8;v++)if(!dot(a,v)&&!dot(b,v))orth[a][b]=v;
 }
 for(int x=0;x<256;x++)for(int v=0;v<8;v++)for(int i=0;i<8;i++)if(x>>i&1)
    permuted[x][v]|=1<<(i^v);
 for(auto&r:allowed)for(int&v:r)v=254;
 if(T==38)allowed[0][1]=0x54;
}
int limit_pair(int a,int b,int c,int d,int ok){
 auto &p=edge(a,b),&q=edge(c,d);
 int m=edge(a,c).m,n=edge(a,d).m;
 for(int y=normals(q.a);y;y&=y-1){
    int f=countr_zero(M(y));
    int t=plane[f]|1;
    int r=permuted[t][q.s];
    for(int j=0;j<p.n;j++){
       int u=p.q[j];
       int v=m&permuted[edge(b,c).m][u],w=n&permuted[edge(b,d).m][u];
       if(((t&v)||(r&w))&&((~t&v)||(~r&w)))continue;
       // If the values on neighbours in CD cannot vary, no nonzero
       // coefficient at this displacement is possible.
       for(int z=ok&~(1<<f);z;z&=z-1){
          int g=countr_zero(M(z)),D=orth[f][g];
          if((p.a&&dot(p.a,D))||(!p.a&&D!=1)||(p.m>>(u^D)&1))ok^=1<<g;
       }
       if(!ok)return 0;
    }
 }
 return ok;
}
bool quad(int a,int b,int c,int d,int f,int g){
 int &ok=allowed[f][g];
 ok=limit_pair(a,b,c,d,ok); if(!ok)return false;
 ok=limit_pair(a,c,b,d,ok); if(!ok)return false;
 ok=limit_pair(a,d,b,c,ok); if(!ok)return false;
 ok=limit_pair(b,c,a,d,ok); if(!ok)return false;
 ok=limit_pair(b,d,a,c,ok); if(!ok)return false;
 ok=limit_pair(c,d,a,b,ok);
 if(!ok)return false;
 if(g<d||(g==d&&f<c)){
     int h=normals(E[f][g].a);
     if((ok&h)!=h)return false;
 }
 return true;
}
struct Restore{
 int *p[6],v[6],n=0;
 ~Restore(){for(int i=0;i<n;i++)*p[i]=v[i];}
 bool push(int i,int j){
    for(int a=0;a<i;a++)for(int b=a+1;b<i;b++){
       int m=63-(1<<a)-(1<<b)-(1<<i)-(1<<j);
       int f=countr_zero((M)m),g=countr_zero((M)m&(m-1));
       p[n]=&allowed[f][g];v[n++]=allowed[f][g];
       if(!quad(a,b,i,j,f,g))return false;
    }
    return true;
 }
};
