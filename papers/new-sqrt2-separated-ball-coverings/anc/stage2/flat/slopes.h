// Bounds in units of 1e-4, positive numbers here are allowed losses.
// Row 12 is inactive. Row -1 as a bound means not requested.
constexpr int slopes[3]={0,12,28};
constexpr int loss[3][14]={
{1840,1840,1840,1840,1840,1840,1314,1840,1840,1840,1840,1840,-1,1840},
{-1,-1,-1,-1,-1,-1,1324,-1,1295,-1,-1,-1,-1,-1},
{1400,1430,1220,1240,1280,1220,1372,1220,1330,1050,1260,1150,-1,1250}
};
