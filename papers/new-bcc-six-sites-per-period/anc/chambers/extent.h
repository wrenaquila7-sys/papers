// Include inside Orient. Enable after all the U labels have been chosen.
// Try at most one extra offset per marked block, allowing 3 for each unmarked block.
// The minimum number of extra offsets in marked blocks is
//     36-maxwalls - marks - 3 * missing.
int tests=0;
bool extRec(int i,int need,M skip,int cc,vector<vector<Edge>> &choices){
    if(!need)return true;
    if(choices.size()-i<need)return false;
    if(++tests>180)return true;
    int start=n;
    for(auto e:choices[i]){
        auto b=edge[first[e.a][e.b]];int dx=e.x-b.x,dy=e.y-b.y;
        int sg=dx*dy;
        if(cc*sg<0)continue;
        push(e.a,e.b,e.x,e.y);
        if(need>0&&(!direction(0,1,ycap,ytop)||!direction(1,0,xcap,xtop))){n=start;continue;}
        if(!dual(0,bit(n)-1,bit(marks)-1,0,24)&&extRec(i+1,need-1,skip,sg?sg:cc,choices)){n=start;return true;}
        n=start;
    }
    return extRec(i+1,need,skip,cc,choices);
}
bool extent(int limit){
    vector<vector<Edge>> choices;
    int need=36-limit-marks;
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(du[i][j]<0)need-=3;
    if(need<=0)return true;
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(!du[i][j]){
        Edge b=edge[first[i][j]];
        vector<Edge> v;
        for(int dx=-1;dx<=1;dx++)for(int dy=-1;dy<=1;dy++)if(dx||dy){
            push(i,j,b.x+dx,b.y+dy);
            if(direction(0,1,ycap,ytop)&&direction(1,0,xcap,xtop)&&!dual(0,bit(n)-1,bit(marks)-1,0,24))v.push_back(edge[n-1]);
            n=marks;
        }
        if(!v.empty())choices.push_back(v);
    }
    if(choices.size()<need)return false;
    cnt[12]++;
    sort(choices.begin(),choices.end(),[](auto&a,auto&b){return a.size()<b.size();});
    tests=0;
    if(!extRec(0,need,0,0,choices))return false;
    if(tests>180)cnt[14]++;
    return true;
}

