// x = 1400*(T-.75), y = 1400*r. Check the actual cap between knots 4 and 5.
{
    constexpr int cap=83*14, left=4*35, right=5*35;
    constexpr int k=cap/7;
    auto y=[](int x){return std::min(7*x,83*14);};
    assert(7*k==cap && left<k && k<right);
    assert((y(k)-y(left))*(right-k)>=(y(right)-y(k))*(k-left));
    assert(y(k)-y(left)==7*(k-left) && y(k)==y(right));
    for(int i=0;i<=30;++i)
        assert(y(35*i)>=0 && y(35*i)<=7*(35*i) && y(35*i)<=cap);
}
