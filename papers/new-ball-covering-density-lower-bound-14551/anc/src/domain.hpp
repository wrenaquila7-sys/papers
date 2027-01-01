#pragma once
#ifndef DOMAIN38
#define DOMAIN38 490479
#endif
namespace Domain38 {
constexpr int sep=DOMAIN38/1000, threshold=DOMAIN38%1000;
constexpr int alo=(sep<490?35:34),ahi=132;
constexpr int phase=(sep<490?35:36),last=phase-25;
static_assert(DOMAIN38==490479);
}
