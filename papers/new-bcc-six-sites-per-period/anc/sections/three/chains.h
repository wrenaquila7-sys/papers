struct ChainTest:Eligible {
    struct Patch {M spoke,t,once;};
    vector<Patch> options[6]; int list[6],l=0;
    M wall,target;
    bool complete(M want,M ups,M extra=0){
       if(dual(used,support|extra,ups|extra,target,extra?60:150))return true;
       if(!want)return false;
       int i=low(want);tally[5]++;
       for(M z=use[i][0]&~faces;z;z&=z-1){
          M g=tri[low(z)];
          if(g&support&~wall)continue;
          M a=extra|g;
          if(!consistent(wall|a))continue;
          if(!complete(want&~g,ups,a))return false;
       }
       return true;
    }
    void fan(int i,M f,M one,M two,M picked){
        if(!f){
           if(!picked||((one&~two)&~wall)||((wall&inc[i])&~one))return;
           options[i].push_back({one,picked,one&~two});return;
        }
        M m=f&-f,t=tri[low(m)]&inc[i];
        assert(popcount(t)==2);
        fan(i,f^m,one,two,picked);
        if(!(two&t))fan(i,f^m,one|t,two|(one&t),picked|m);
    }
    long long tally[12]={};
    bool fill(int k,M spoke,M marked,M full,M once,M want){
       if(k==l){
          tally[3]++;
          assert(!once);
          for(U z=used;z;z&=z-1){
             M r=privateQ[low(z)]&~marked;
             if(r&(r-1))return true;
          }
          if(!complete(want,spoke)){tally[4]++;return false;}
          return true;
       }
       int i=list[k];
       for(auto [s,f,o]:options[i]){
           if((s&spoke&~wall)||(f&full))continue;
           M newonce=once^o;
           if(newonce&~pending[k+1])continue;
           tally[2]++;
           if((s&~spoke)&&dual(used,support,spoke|s,target,24))continue;
           if(!fill(k+1,spoke|s,marked|f,full|(marked&f),newonce,want|o))return false;
       }
       return true;
    }
    M pending[7];
    bool finish(M w,M twice,int star){
       tally[0]++;
       wall=w;target=twice;l=0;
       for(int i=0;i<6;i++)if(!(star>>i&1)){
          M f=0;
          for(M z=has[i]&faces&~three;z;z&=z-1)if(!(tri[low(z)]&inc[i]&~cand[i]))f|=z&-z;
          auto &v=options[i];v.clear();fan(i,f,0,0,0);
          if(!v.size())return true;
          list[l++]=i;
       }
       sort(list,list+l,[&](int i,int j){return options[i].size()<options[j].size();});
       pending[l]=0;
       for(int k=l-1;k>=0;k--)pending[k]=pending[k+1]|inc[list[k]];
       tally[1]++;
       return fill(0,w,multi,three,0,0);
    }
};
