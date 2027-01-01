#pragma once
// Included inside Proof37 in rates.hpp. Exact integer multipliers for
// both signed base prices and phase prices, in increasing station order.
static_assert(Q/Table37::S == 4096 && NS == 37);
constexpr Z stationFactor[NS]={4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096,4096};
// Multiples of 10^-6. Order R, X, long Y, short Y.
constexpr int errorNumerator[4]={19010, 18999, 18999, 18999};
static_assert([]{
    for(auto x:stationFactor)if(x<=0||x>4096)return false;
    for(auto x:errorNumerator)if(x<=0||x>=100000)return false;
    return true;
}());
