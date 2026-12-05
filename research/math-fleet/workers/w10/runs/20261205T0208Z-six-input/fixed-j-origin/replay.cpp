// Independent direct-b enumeration. At the high slopes, test every x in the
// published small-input window by unsigned 128-bit arithmetic and integer sqrt.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>

using U = std::uint64_t;
using W = unsigned __int128;

bool square(W f) {
    U y = static_cast<U>(std::sqrt(static_cast<long double>(f)));
    while (W(y) * y > f) --y;
    while (W(y + 1) * (y + 1) <= f) ++y;
    return W(y) * y == f;
}

int main() {
    constexpr U H = 2048;
    constexpr U X = 16384;
    std::array<bool,256> squares{};
    for (int k=0;k<256;++k) squares[(k*k)%256]=true;
    const std::array<std::pair<U,U>,6> shape =
        {{{945,1352},{7,8},{125,133},{4,119},{104,125},{135,143}}};
    for (auto [B0,C] : shape) for (U B : {B0,C-B0}) {
        for (U a=1; a<=H; ++a) {
            for (U b=a+1; (C-B)*b<C*a; ++b) {
                U d=C*a-(C-B)*b;
                if ((B*a*b)%d) continue;
                U c=B*a*b/d;
                if (std::gcd(std::gcd(a,b),c)!=1) continue;
                if (!(a<b && b<c)) return 1;
                std::vector<U> hits;
                // 128-bit multiplication is safe: b<=29.75*a, c<=1352*a*b.
                for (U x=1; x<=(a>128 ? X : 1024); ++x) {
                    U f0=1+a*x, f1=1+b*x, f2=1+c*x;
                    if (!squares[(f0*f1*f2)&255]) continue;
                    W f=W(f0)*f1*f2;
                    if (square(f)) hits.push_back(x);
                }
                std::printf("%lu %lu %lu %lu %lu",B,C,a,b,c);
                for (U x:hits) std::printf(" %lu",x);
                std::puts("");
            }
        }
    }
}
