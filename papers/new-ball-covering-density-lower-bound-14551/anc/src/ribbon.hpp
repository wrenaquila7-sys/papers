#pragma once
#include "plateau.hpp"
namespace Proof37 {
// The ordinary six-piece estimate remains valid.  When exactly one
// barycentric vertex has not been certified high, draw eight sectors from
// it.  The opposite side is high by convexity. Keep the better of two
// independent upper bounds for the low solid-angle contribution.
struct Ribbon : Mix37::TightCone {
 void trial(int n){
   TightCone::trial(n);
   if(n!=12||!low)return;
   Point a[3]={make({P,0,0}),make({0,P,0}),make({0,0,P})};
   if(int(a[0].high)+int(a[1].high)+int(a[2].high)!=2)return;
   if(a[0].high)std::swap(a[0],a[a[1].high?2:1]);
   assert(!a[0].high&&a[1].high&&a[2].high);
   Z old=low;low=0;
   Point x=edge(a[0],a[1],12);
   for(int i=1;i<=8;i++){
      A b;
      for(int j=0;j<3;j++){
         Z t=(8-i)*a[1].a[j]+i*a[2].a[j];
         assert(!(t%8));b[j]=t/8;
      }
      Point m=make(b);
      // The endpoints were certified for the entire box. For each point
      // of that box, high directions form a convex set on the simplex.
      m.high=true;
      Point y=edge(a[0],m,12);
      extraLow(a[0],x,y);
      x=y;
   }
   low=std::min(old,low);
 }
};
}
