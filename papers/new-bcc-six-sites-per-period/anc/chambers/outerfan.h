
M allExt,markedExt;
bool finishExt(int S){
    struct Case{ M required,spokes;vector<array<int,3>> seam;};
    vector<Case> options[8];
    int ord[8];M ok=rim;
    for(int t=0;t<20;t++){
       if(crosses[t]&markedExt)continue;
       auto [i,j,x,y]=es[t];if(cc[i]==cc[j])continue;
       if(!(bit(t)&allExt)){
           int save=n;bool pass=pushout(bit(t));n=save;if(!pass)continue;
       }
       ok|=bit(t);
    }
    for(int i=0;i<8;i++){
       ord[i]=i;
       M allow=0;
       for(int j=0;j<8;j++)if(i!=j)allow|=ed(i,j)&ok&~rim;
       for(M sub=allow;;sub=(sub-1)&allow){
           if(!((allow&markedExt)&~sub)){
              bool possible=true;int prev=(i+1)%8;
              Case a{sub,sub&~markedExt,{}};
              for(int t=2;t<=7;t++){
                 int v=(i+t)%8;
                 if(t!=7&&!(ed(i,v)&sub))continue;
                 if(!(ok&ed(prev,v))){possible=false;break;}
                 a.required|=ed(prev,v);
                 a.seam.push_back({id[i][prev],id[i][v],id[prev][v]});
                 prev=v;
              }
              if(possible)options[i].push_back(a);
           }
           if(!sub)break;
       }
    }
    sort(ord,ord+8,[&](int i,int j){return options[i].size()<options[j].size();});
    auto rec=[&](auto &&rec,int d,M avail,M taken,int s)->bool{
        if(d==8){
           if(wallLim==8&&pc(um)<17)return false;
           if(dual(bit(s)-1,bit(n)-1,um,0,450)||tight(s,1150))return false;
           return true;
        }
        int m=n;M save=um;
        for(auto &a:options[ord[d]]){
            if(a.spokes&taken)continue;
            n=m;um=save;
            if(!pushout(a.required&~avail))continue;
            FOR(t,a.spokes)um|=bit(ref[lo(t)]);
            if(pc(um)>18||!blocks())continue;
            int r=s;
            for(auto [i,j,k]:a.seam){
               assert(r<63);
               extra[r]=bit(ref[i])|bit(ref[j]);Q[r]=extra[r]|bit(ref[k]);
               assert(pc(Q[r])==3);r++;
            }
            if(!pay(r)&&rec(rec,d+1,avail|a.required,taken|a.spokes,r))return true;
        }
        n=m;um=save;return false;
    };
    return rec(rec,0,allExt,0,S);
}

