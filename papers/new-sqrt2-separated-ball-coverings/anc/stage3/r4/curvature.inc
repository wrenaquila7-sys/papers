// Called in startup() after building the actual interpolant.  w0 is used
// alone on the facet route and with the two constant clips on SEGMENTS.
// The integer table is in millionths, the clip coefficients in thousandths.
{
    auto delta2=[](int w,int i){
        return 1LL*data4[w][i-1]-2LL*data4[w][i]+data4[w][i+1];
    };
    auto clips=[&](int i){return 12*delta2(1,i)+45*delta2(2,i);};
    for(int i=21;i<30;i++){
        // For w0 alone, and for the full combination whenever D >= .045.
        assert(delta2(0,i)>=0);
        assert(45*delta2(0,i)+clips(i)>=0);
    }
    for(int i=19;i<=30;i++){
        assert(data4[1][i]>=0 && data4[2][i]>=0);
        assert(data4[0][i]>=(i==19?-1:0));
    }
    // Regression control: at D=.045 a single line through knot 19 fails.
    assert(45*delta2(0,19)+clips(19)==-6624531);
    for(int i:{1,8,9,10})
        assert((pt(2*K)*knots[5][i]-knots[5][i-1]-knots[5][i+1]).l>=0);
    // The other extension is the minimum of two lines, slopes 7 then 0.
    #include "ramp.inc"
    // Exact differentiability of the unclipped combination at the BCC knot.
    assert(delta2(0,18)+delta2(1,18)+delta2(2,18)==0);
    assert(data4[0][18]+data4[1][18]+data4[2][18]==304853);
    for(int i=0;i<=30;i++){
        if(i<=16||i>=21)assert(data4[1][i]==0 && data4[2][i]==0);
        if(i<=16)assert(data4[0][i]<=0);
        if(i>=22)assert(data4[0][i]==0);
    }
    for(int i=0;i<=30;i++)assert(knots[5][i].l>=0);
}
