struct Eligible:Local{
  M single=0,multi=0,faces=0,three=0,privateQ[24]={};
  long long counts[16]={};
  M cand[6],allAllowed;
  void setup(){
     single=multi=faces=three=0;
     for(U z=used;z;z&=z-1){
         int i=low(z);
         three|=multi&face[i];multi|=faces&face[i];faces|=face[i];
     }
     single=faces&~multi;
     for(U z=used;z;z&=z-1)privateQ[low(z)]=single&face[low(z)];
  }
  M use[36][2]={},has[6]={};
  void init(string s){
     Local::init(s);
     for(int j=0;j<tri.size();j++)for(M z=tri[j];z;z&=z-1){
        int i=low(z);has[A[i]]|=1ULL<<j;has[B[i]]|=1ULL<<j;
        use[i][0]|=1ULL<<j;
     }
  }
  bool eligible(M w,M twice,int star){
     counts[0]++;
     if(w&forbidden)return false;
     M allowed=support&~(twice|forbidden);
     for(int i=0;i<6;i++)cand[i]=star>>i&1?0:allowed&inc[i];
     M marks=0;
     for(;;){
        bool repeat=false;
        marks=0;
        for(int i=0;i<6;i++)if(!(star>>i&1)){
          M one=0,two=0;
          for(M z=cand[i];z;z&=z-1){M t=use[low(z)][0];two|=t&one;one|=t;}
          M f=two&faces&~three;
          if(!f)return false;
          marks|=f;
          M r=0;
          for(M z=cand[i];z;z&=z-1){
             M t=use[low(z)][0]&f;
             if(t&&((t&(t-1))||((z&-z)&w)))r|=z&-z;
          }
          if((w&inc[i]&~r))return false;
          if(r!=cand[i]){cand[i]=r;repeat=true;}
        }
        if(!repeat)break;
     }
     counts[1]++;
     for(U z=used;z;z&=z-1){
        int i=low(z);
        M t=privateQ[i]&~marks;
        if(t&(t-1))return false;
     }
     counts[2]++;
     return true;
  }
};
