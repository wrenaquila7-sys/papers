void five(int m,int without=0){
 assert(popcount(unsigned(m))==5);
 for(int v=m;v;v&=v-1)if((m^(v&-v))!=without)chosen.push_back(m^(v&-v));
}
void cases12(){
 chosen.clear();start();
 for(int i=0;i<Q;i++)if(popcount(unsigned(i))==5)
 for(int j=i+1;j<Q;j++)if(popcount(unsigned(j))==5){
    int h=popcount(unsigned(i&j));
    if(h==4){
        chosen.clear();five(i,i&j);five(j,i&j);start();
    }
    if(h==3||h==2){
        chosen.clear();five(i);five(j);start();
    }
 }
}
