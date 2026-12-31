// Include after frozen.hpp. Grid coordinates in this file use hundredths.
// The last strip in each direction is constant in that direction (clipping).
#pragma once
struct Span {int first,last;};
template<int N> Span cells(const int (&knots)[N],I u){
    REQUIRE(0<=u.l && u.h<=knots[N-1]);
    // Keep both incident closed cells in case of contact with an interior knot.
    int i=int(std::lower_bound(knots+1,knots+N,u.l)-knots)-1;
    int j=int(std::upper_bound(knots,knots+N-1,u.h)-knots)-1;
    REQUIRE(0<=i && i<=j && j<N-1);
    return {i,j};
}
inline I weight(const int *a,int i,I u){
    return meet((u-a[i])/(a[i+1]-a[i]),I(0,1));
}
inline I mix(I a,I b,I w){return a+(b-a)*w;}
inline I node_val(int e,int i,int j){return I(node[e][i][j])*0x1p-30;}
inline I with_sign(I pos,I s){
    if(s.l>=0) return pos;
    if(s.h<=0) return -pos;
    return sym(pos.mag());
}

// A point can itself be enclosed by a small interval crossing grid lines.
inline I coupling(int e,I theta,I s){
    I x=100*theta, y=100*abs_i(s);
    Span a=cells(X,x), b=cells(Y,y);
    I v;
    for(int i=a.first;i<=a.last;++i) for(int j=b.first;j<=b.last;++j){
        I p=weight(X,i,x), q=weight(Y,j,y);
        I lower=mix(node_val(e,i,j),node_val(e,i+1,j),p);
        I upper=mix(node_val(e,i,j+1),node_val(e,i+1,j+1),p);
        I f=mix(lower,upper,q);
        v=(i==a.first && j==b.first) ? f : hull(v,f);
    }
    return with_sign(v,s);
}

struct Partial { I theta,s; };
inline Partial slopes(int e,I theta,I s){
    I x=100*theta, y=100*abs_i(s);
    Span a=cells(X,x), b=cells(Y,y);
    Partial v;
    for(int i=a.first;i<=a.last;++i) for(int j=b.first;j<=b.last;++j){
        I p=weight(X,i,x), q=weight(Y,j,y);
        I ll=node_val(e,i,j),lr=node_val(e,i+1,j),
          ul=node_val(e,i,j+1),ur=node_val(e,i+1,j+1);
        I dx=100*mix(lr-ll,ur-ul,q)/(X[i+1]-X[i]);
        I dy=100*mix(ul-ll,ur-lr,p)/(Y[j+1]-Y[j]);
        if(i==a.first && j==b.first) v={dx,dy};
        else v={hull(v.theta,dx),hull(v.s,dy)};
    }
    // Negative s reverses the theta slope only. At s=0 the column is zero.
    return {with_sign(v.theta,s),v.s};
}
