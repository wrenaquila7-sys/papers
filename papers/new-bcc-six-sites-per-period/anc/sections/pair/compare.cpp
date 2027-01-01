// Independent enumeration of incidence sizes for five and six colours.
// Enumerate every ordered vector by its defect from the all-maximal vector.
// Degree order and canonicalisation are used only at complete vectors.
#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error enable assertions
#endif
using Word=uint64_t;
using Key=pair<Word,Word>;
using V=array<int,6>;
using M=array<int,15>;
using D=array<int,10>;
struct Map {V v;M m;D d;};
int N,ne;
bool paired;
V degree;
M m;
D labels;
struct Pair {int a,b;};
Pair edge[15];
int idx[6][6],tr[10],pos[64];
vector<Map> group;
vector<Key> claimed,found;
vector<const Map*> ties;
Word least;
void init(int n,bool p){
    claimed.clear(); found.clear();group.clear();ties.clear();
    N=n;paired=p; ne=0;
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
        idx[i][j]=idx[j][i]=ne;edge[ne++]={i,j};
    }
    if(N==6){
        int a=0;
        for(int i=1;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
            int v=(1<<i)|(1<<j)|(1<<k);
            tr[a]=v;pos[v]=pos[v^63]=a++;
        }
        assert(a==10 && tr[9]==56);
    }
    V v={0,1,2,3,4,5};
    do{
        if(paired&&(v[0]/3!=v[1]/3||v[0]/3!=v[2]/3))continue;
        Map h{};h.v=v;
        for(int e=0;e<ne;e++)h.m[e]=idx[v[edge[e].a]][v[edge[e].b]];
        if(N==6)for(int j=0;j<10;j++){
            int x=0;
            for(int i=0;i<6;i++)if(tr[j]>>i&1)x|=1<<v[i];
            h.d[j]=pos[x];
        }
        group.push_back(h);
    }while(next_permutation(v.begin(),v.begin()+N));
    assert(group.size()==(n==5?120:p?72:720));
}
bool ordered(const V &v){
    for(int i=1;i<N;i++)if(!(paired&&i==3)&&degree[v[i]]>degree[v[i-1]])return false;
    return !paired||degree[v[3]]<=degree[v[0]];
}
void canonical(){
    ties.clear();least=~Word(0);
    for(const auto &h:group)if(ordered(h.v)){
        Word a=0;
        for(int e=0;e<ne;e++)a=a*8+m[h.m[e]];
        if(a<least){least=a;ties.clear();}
        if(a==least)ties.push_back(&h);
    }
    assert(ties.size());
}
Key normalized(){
    if(N==5)return {least,0};
    Word best=~Word(0);
    for(auto h:ties){
        Word r=0;
        for(int i:h->d)r=16*r+labels[i];
        best=min(best,r);
    }
    return {least,best};
}
void setdegrees(){
    degree.fill(0);
    for(int i=0;i<ne;i++){
        auto [a,b]=edge[i];
        degree[a]+=m[i];degree[b]+=m[i];
    }
}

// Keep the type decoration separate. The untyped canonical order need only be
// minimized once, then all ties are tried when decorating.
Key decorate(int simplex){
   Word best=~Word(0);
   for(auto h:ties){
      Word r=0;
      for(int i:h->m)r=r*2+((simplex>>i)&1);
      for(int i:h->d)r=r*16+labels[i];
      best=min(best,r);
   }
   return {least,best};
}
int forced,large;
void read_table(string path){
    ifstream f(path); assert(f);string s;
    while(f>>s){
        assert(s.size()==25);
        int simplex=0;
        for(int j=0;j<15;++j){
            m[j]=s[j]-48;
            if(m[j]==5){m[j]--;simplex+=1<<j;}
        }
        for(int j=0;j<10;++j){
            char c=s[15+j]; labels[j]=c>='a'?8+c-'a':c-'0';
            assert(0<=labels[j]&&labels[j]<=11);
        }
        setdegrees();canonical();claimed.push_back(decorate(simplex));
    }
    assert(f.eof());
}
bool five(int T){
    int r[5],f[15];
    for(int i=0;i<5;i++)if((r[i]=T+4-2*degree[i])<0)return false;
    for(int e=0;e<10;e++){
        auto [i,j]=edge[e];
        f[e]=T-r[i]-r[j];
        if(f[e]<3*m[e]||(!m[e]&&f[e]))return false;
    }
    for(int e=0;e<10;e++){
        auto [a,b]=edge[e];
        int q=(r[a]+r[b])/2;
        int x[3],h=0;
        for(int z=0;z<10;z++){
            auto [i,j]=edge[z];
            if(a==i||b==i||a==j||b==j)continue;
            x[h++]=m[z];
            if(!q&&f[z]<4*m[z])return false;
        }
        sort(x,x+3);
        if(x[0]+x[1]+x[2]<5||(x[2]<=2&&q>1))return false;
        int cap=0;
        for(int i=0;i<x[0];i++)cap+=min(x[2],x[1]-x[0]+2*i+1);
        if(q>cap)return false;
    }
    return true;
}
struct Choice {int value,delta;};
struct Split {
    int id,lo,hi,extra;
    int pairs[6],base[2];
    vector<Choice> menu;
};
Split sp[10];
int T,order6[10],maxRest[11],avail[15],minimum[15];
void alltypes(){
    int allow=large,need=forced;
    vector<int> equal;
    for(int i=0;i<10;i++)for(int b=0;b<=1;b++){
        int p=0,sm=5;
        for(int j=0;j<3;j++){
            int k=sp[i].pairs[3*b+j];
            if(m[k]==4)p|=1<<k;
            sm=min(sm,m[k]);
        }
        int base=sp[i].base[b];
        if(labels[i]>=8||base-labels[i]>=6){allow&=~p;continue;}
        if(!labels[i]&&(base==3||sm==1))need|=p;
        if(base-labels[i]==5 && popcount(unsigned(p))==2){
            if(sm==3)equal.push_back(p);
            else {assert(sm==2);need|=p;}
        }
    }
    if(need&~allow)return;
    for(int set=allow;set>0;set=(set-1)&allow)if(!(need&~set)){
        bool good=true;
        for(int p:equal)if((p&set)&&((p&set)!=p))good=false;
        if(good)found.push_back(decorate(set));
    }
}
bool ok6(){
    int R[6][6]={};
    for(int i=0;i<10;i++){
        auto &s=sp[i];
        for(int k=0;k<6;k++){
            int j=s.pairs[k];
            if(!m[j]&&avail[j])return false;
            int q=s.base[k/3]-(labels[i]<8?labels[i]:labels[i]-10);
            if(paired&&m[j]>=3&&2*q>avail[j])return false;
            if(s.base[k/3]==6&&m[j]==3&&labels[i]<8){
                if(q==6&&avail[j]<15)return false;
                
            }
        }
    }
    if(!paired)return true;
    for(int i=0;i<15;i++){
        auto [a,b]=edge[i];
        int v=avail[i]+T+8-2*(degree[a]+degree[b]);assert(v>=0);
        R[a][b]=R[b][a]=v;
    }
    int seen=0;
    for(int i=0;i<9;i++)if(labels[i]>=8){
        int h=tr[i];if(popcount(unsigned(h&7))!=1)h^=63;
        int x=countr_zero(unsigned(h&7)),y=countr_zero(unsigned(56&~h));
        if(seen&((1<<x)|(1<<y)))return false;
        seen|=(1<<x)|(1<<y);
        int p=0,q=0;
        for(int l=0;l<3;l++)if(l!=x){
            p+=R[l][y];
            for(int r=3;r<6;r++)if(r!=y&&R[l][r])return false;
        }
        for(int r=3;r<6;r++)if(r!=y)q+=R[x][r];
        if(min(p,q)<6)return false;
        for(int j=0;j<15;j++){
            auto [a,b]=edge[j];
            if(a/3==b/3&&a!=x&&b!=x&&a!=y&&b!=y&&R[a][b]<6)return false;
        }
    }
    return true;
}
void select6(int level,int left){
    if(left<0||left>maxRest[level])return;
    if(level==10){if(ok6())alltypes();return;}
    auto &s=sp[order6[level]];
    int lim=left;
    for(int j:s.pairs)lim=min(lim,avail[j]-minimum[j]);
    for(auto choice:s.menu){
        int d=choice.delta-s.lo;
        if(d>lim||d+maxRest[level+1]<left)continue;
        labels[s.id]=choice.value;
        for(int j:s.pairs)avail[j]-=d;
        select6(level+1,left-d);
        for(int j:s.pairs)avail[j]+=d;
    }
}
void six(int t){
    T=t;

    if(!paired&&(T>49||count(m.begin(),m.end(),4)<2))return;
    forced=large=0;
    for(int j=0;j<15;j++)if(m[j]==4)large|=1<<j;
    if(!large)return;
    for(int i=0;i<15;i++){
        auto [a,b]=edge[i];
        minimum[i]=max(3*m[i],2*(degree[a]+degree[b])-T-8);
        avail[i]=0;
        if(m[i]<=1)for(int j=0;j<15;j++)if(m[j]<=2){
            auto [x,y]=edge[j];
            if(a!=x&&a!=y&&b!=x&&b!=y){
                int v=63^(1<<a)^(1<<b)^(1<<x)^(1<<y);
                int k=idx[countr_zero(unsigned(v))][31-countl_zero(unsigned(v))];
                if(m[k]!=4)return;
                forced|=1<<k;
            }
        }
    }
    int goal=T-38;
    for(int i=0;i<10;i++){
        auto &s=sp[i];s.menu.clear();s.id=i;
        int low=0,high=7,ext=0,mind=3;
        for(int b=0;b<2;b++){
            int mask=tr[i]^(63*b),h=0;array<int,3> vec;
            for(int j=0;j<15;j++){
                auto [x,y]=edge[j];
                if((mask>>x&1)&&(mask>>y&1)){
                    s.pairs[3*b+h]=j;vec[h++]=m[j];
                }
            }
            assert(h==3);
            sort(vec.begin(),vec.end());auto [x,y,z]=vec;
            int a=s.base[b]=x+y+z-5;

            int cap=(x==4?4:min(x*y,6));
            low=max(low,a-cap);high=min(high,a);
            mind=x<3?-1:min(mind,a-4);
            ext+=a-4;
        }
        if(!paired||i!=9)for(int l=low;l<=high;l++)s.menu.push_back({l,l});
        if(paired&&T>=36+ext)for(int d=0;d<=mind;d++)
            if(T>=32+2*ext-d)s.menu.push_back({8+d,d-2});
        if(s.menu.empty())return;
        s.lo=7;s.hi=-2;
        for(auto c:s.menu){s.lo=min(s.lo,c.delta);s.hi=max(s.hi,c.delta);}
        for(int k=0;k<6;k++)avail[s.pairs[k]]+=s.base[k/3]-s.lo;
        goal-=s.lo;
        order6[i]=i;
    }
    if(goal<0)return;
    for(int i=0;i<15;i++)if(avail[i]<minimum[i])return;
    canonical();if(ties[0]!=&group.front())return;
    sort(order6,order6+10,[](int a,int b){return sp[a].menu.size()<sp[b].menu.size();});
    for(int i=9;i>=0;i--){
        auto &s=sp[order6[i]];
        maxRest[i]=maxRest[i+1]+s.hi-s.lo;
    }
    select6(0,goal);
}
long long scanned;
void fill_vector(int k,int defect,int total){
    if(k==ne){
        scanned++;
        setdegrees();
        if(!ordered(group.front().v))return;
        if(N==5){
            if(five(total-5)){canonical();found.push_back(normalized());}
        }else if(total<=45)six(total-6);
        return;
    }
    auto [i,j]=edge[k];int cap=N==5?6:4;
    int md=min(defect,paired&&i/3==j/3?1:cap);
    for(int d=0;d<=md;d++){
        m[k]=cap-d;
        fill_vector(k+1,defect-d,total+cap-d);
    }
}
void compare(){
    sort(claimed.begin(),claimed.end());sort(found.begin(),found.end());
    found.erase(unique(found.begin(),found.end()),found.end());
    cout<<"vectors "<<scanned<<" computed "<<found.size()<<" listed "<<claimed.size()<<endl;
    if(found!=claimed){
        auto a=mismatch(found.begin(),found.end(),claimed.begin(),claimed.end());
        if(a.first!=found.end())cerr<<"computed "<<oct<<a.first->first<<" "<<hex<<a.first->second<<endl;
        if(a.second!=claimed.end())cerr<<"listed "<<oct<<a.second->first<<" "<<hex<<a.second->second<<endl;
        abort();
    }
    cout<<"PASS full size sets"<<endl;
}

int main(){
    for(bool p:{true}){
        init(6,p);scanned=0;
        fill_vector(0,18,0);
        cout<<"paired "<<p<<" all ordered size vectors "<<scanned<<endl;
        if(p)read_table("cases");
        
        cout<<"raw rows "<<claimed.size()<<endl;
        sort(claimed.begin(),claimed.end());
        claimed.erase(unique(claimed.begin(),claimed.end()),claimed.end());
        compare();
        auto k=claimed.back();
        claimed.pop_back();
        assert(found!=claimed&&k==found.back());
        cout<<"control deletion detected"<<endl;
    }
}
