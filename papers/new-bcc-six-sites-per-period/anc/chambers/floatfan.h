
    bool fans(Polygon &p,M possible){
       int g=p.g,b=p.b;
       for(int i=0;i<g;i++){
          Vertex z;z.src=i;
          auto tryfan=[&](vector<int> v){
             bool cycle=i>=b;
             if(v.size()<(cycle?3:2)||v.size()-(cycle?0:2)+pc(um)>16)return;
             if(cycle)v.push_back(v[0]);
             Option o{};
             for(int j=1;j<v.size();j++){
                int l=v[j-1],r=v[j];
                int a=p.pos[i][l],d=p.pos[i][r],c=p.pos[l][r];
                M use=token(a)|token(d)|token(c);
                if(use&~possible)return;
                o.use|=use;o.ray|=token(a)|token(d);
                o.tri.push_back({a,d,c});
             }
             z.choice.push_back(move(o));
          };
          auto insert=[&](auto&&insert,vector<int> v,int h)->void{
             if(h==g){tryfan(v);return;}
             insert(insert,v,h+1);
             if(i==h)return;
             int last=v.size()-(i<b);
             for(int j=1;j<=last;j++){
                auto q=v;q.insert(q.begin()+j,h);
                insert(insert,move(q),h+1);
             }
          };
          if(i<b){
             for(int m=0;m<(1<<(b-3));m++){
                if(pc(m)+pc(um)>16)continue;
                vector<int> slice;
                for(int j=1;j<b;j++)if(j==1||j==b-1||(m>>(j-2)&1))slice.push_back((i+j)%b);
                insert(insert,move(slice),b);
             }
          }else{
             for(int m=1;m<(1<<b);m++){
                if(pc(m)+pc(um)>16)continue;
                vector<int> slice;
                FOR(v,m)slice.push_back(lo(v));
                insert(insert,move(slice),b);
             }
          }
          if(z.choice.empty())return false;
          va.push_back(move(z));
       }
       return true;
    }

