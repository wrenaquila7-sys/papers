// Each mask marks the vertices of an edge-choice clause. If none of them is
// used, the entire graph occurs in a strictly earlier window, after an
// explicit relabelling, basis change and translation of representatives.
vector<M> cuts[66];
M mandatory;
void readmaps(){
    ifstream f("w.txt");
    int x[66][5][5][4],y[66][5][5][4];
    for(int r=0;r<66;r++)for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int e=0;e<4;e++){
       f>>x[r][i][j][e]>>y[r][i][j][e];assert(f);
       x[r][j][i][e]=-x[r][i][j][e];y[r][j][i][e]=-y[r][i][j][e];
    }
    ifstream g("mix/maps.dat");
    int r,t;
    while(g>>r>>t){
       assert(t>=0&&t<r&&r<66);
       int p[5],a,b,c,d,h,k[5],l[5];M q;
       int seen=0;
       for(auto&u:p){g>>u;assert(g&&0<=u&&u<5);seen|=1<<u;}
       assert(seen==31);
       g>>a>>b>>c>>d;
       assert(g&&max({abs(a),abs(b),abs(c),abs(d)})<=1&&abs(a*d-b*c)==1);
       for(int i=0;i<5;i++){g>>h;assert(g&&abs(h)<128);k[i]=(h+136)%16-8;l[i]=(h-k[i])/16;}
       g>>q;assert(g&&q&&(q&~all)==0);
       int e=0;
       for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int z=0;z<4;z++,e++)if(!(q&B(e))){
          int X=x[r][i][j][z],Y=y[r][i][j][z];
          bool ok=false;
          for(int m=0;m<4;m++){
             ok|=(a*X+b*Y+k[j]-k[i]==x[t][p[i]][p[j]][m]&&c*X+d*Y+l[j]-l[i]==y[t][p[i]][p[j]][m]);
          }
          assert(ok);
       }
       cuts[r].push_back(q);
    }
}
