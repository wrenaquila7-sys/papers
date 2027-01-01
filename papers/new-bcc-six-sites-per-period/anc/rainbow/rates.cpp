#include "match.cpp"
int pairidx[5][5];array<int,2> pairs[10];
struct Pattern{
 int t[10];
 int ix(int a,int b)const{return t[pairidx[a][b]];}
 int m(int a,int b)const{return size1(ix(a,b));}
 int n(int a)const{int tot=0;for(int j=0;j<5;j++)if(a!=j)tot+=m(a,j);return tot;}
 int T()const{int tot=-5;for(int u:t)tot+=size1(u);return tot;}
 int r(int i)const{return T()+4-2*n(i);}
 int f(int i,int j)const{return T()-r(i)-r(j);}
 int q(int a,int b,int c)const{return (f(a,b)-r(c))/2;}
 bool operator<(const Pattern&p)const{return lexicographical_compare(t,t+10,p.t,p.t+10);}
 bool operator==(const Pattern&p)const{return equal(t,t+10,p.t);}
};
ostream&operator<<(ostream&o,const Pattern &p){for(int t:p.t)o<<t;return o;}
bool full(int t){return (t>=4&&t<=6)||t==8;}
Pattern perm(const Pattern&p,const array<int,5>&s){
 Pattern r;
 for(int i=0;i<10;i++)r.t[i]=p.ix(s[pairs[i][0]],s[pairs[i][1]]);
 return r;
}
void ini(){
 int k=0;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)pairidx[i][j]=pairidx[j][i]=k,pairs[k++]={i,j};
}
using cost=array<long long,4>;
set<Pattern> okpat;
bool basic(const Pattern&p){
   for(auto [i,j]:pairs)if(!full(p.ix(i,j))){
      int n=0;
      for(auto [a,b]:pairs)if(a!=i&&a!=j&&b!=i&&b!=j&&!full(p.ix(a,b))){
         n++;
         if(p.m(i,j)<3||p.m(a,b)<3)return false;
      }
      if(n==3)return false;
   }
   return true;
}
auto &mat(const Pattern&p,int i){
   int u=9-i;
   return match[p.ix(0,i)][p.ix(1,i)][p.m(u==7?3:2,u==5?3:4)];
}
long long np=0,mult=0,m2=0;
void choose(Pattern &p){
   if(anchor==6 && find(p.t,p.t+10,8)!=p.t+10)return;
   if(!basic(p))return;
   cost best={LLONG_MAX,0,0,0};
   Pattern r;
   bool has=false;
   for(auto [u,v]:pairs)if(p.ix(u,v)==anchor){
      has=true;
      for(int l=0;l<2;l++){
         swap(u,v);
         array<int,5> s={u,v};int k=2;
         for(int i=0;i<5;i++)if(i!=u&&i!=v)s[k++]=i;
         do{
            Pattern z=perm(p,s);
            cost c{1};
            for(int h=2;h<5;h++){
              int a=z.ix(0,h),b=z.ix(1,h),d=z.m(h==2?3:2,h==4?3:4);
              int n=(a&&b)?match[a][b][d].size():1;
              if(!n)return;
              c[0]*=n;c[h-1]=n;
            }
            if(c<best||(c==best&&z<r))best=c,r=z;
         }while(next_permutation(s.begin()+2,s.end()));
      }
   }
   if(!has)return;
   if(okpat.insert(r).second){
      np++;mult+=best[0];m2+=best[1]*best[2];
   }
}
void entries(Pattern &p,int pos){
 if(pos==10){choose(p);return;}
 entries(p,pos+1);
 if(p.t[pos]==4){
    p.t[pos]=7;entries(p,pos+1);p.t[pos]=4;
 }else if(p.t[pos]==6 && anchor==8){
    p.t[pos]=8;entries(p,pos+1);p.t[pos]=6;
 }
}
void patterns(){
 ifstream f("counts.dat"); assert(f);string s;long long records=0;
 while(f>>s){records++;assert(s.size()==10);if(s[0]-48!=big)continue;
    Pattern p;
    for(int i=0;i<10;i++)p.t[i]=s[i]-48;
    entries(p,0);
 }
 assert(records==47241);for(auto &p:okpat)for(int x:p.t)assert(x>0);
 cout<<"patterns "<<np<<" product "<<mult<<" first2 "<<m2<<endl;
}
