#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>

using U = std::uint64_t;
using Mask = std::uint32_t;
using Counts = std::array<U,32>;
constexpr unsigned precision = 18;

int main(int argc, char **argv) {
    const bool weighted = argc == 2 && std::string(argv[1]) == "--index-weights";
    if (argc != 1 && !weighted) return 2;
    unsigned transition[32][10]{};
    for (unsigned state=0; state<32; ++state) {
        unsigned endpoints=0;
        for (int i=0; i<10; ++i)
            if ((state >> std::min(i,9-i))&1) endpoints |= 1u<<i;
        for (unsigned d=0; d<10; ++d)
            transition[state][d]=((endpoints<<d)|(endpoints>>d)) & 31;
    }
    Mask pre[10][4][256]{};
    for (int d=0; d<10; ++d)
        for (unsigned byte=0; byte<4; ++byte)
            for (unsigned value=0; value<256; ++value)
                for (unsigned s=0; s<32; ++s) {
                    unsigned target=transition[s][d];
                    if (target/8==byte && ((value>>(target%8))&1))
                        pre[d][byte][value] |= Mask(1)<<s;
                }
    Mask accepting=0;
    for (unsigned s=0; s<32; ++s) if (s&27) accepting |= Mask(1)<<s;
    auto accepts = [&](U y,unsigned width) {
        Mask mask=accepting;
        for (unsigned i=0; i<width; ++i,y/=10) {
            auto &table=pre[y%10];
            mask=table[0][mask&255] | table[1][(mask>>8)&255] |
                 table[2][(mask>>16)&255] | table[3][mask>>24];
        }
        return mask;
    };
    Counts lower{}, singular{};
    U q=1, power10=1, root_weight=2;
    for (unsigned r=1; r<=precision; ++r) {
        Counts next{};
        for (unsigned s=0; s<32; ++s)
            for (unsigned d=0; d<10; ++d)
                next[s] += lower[transition[s][d]];
        lower=next;
        power10*=10;
        singular.fill(0);
        // Previous uncertainty iff 8*y+1 is divisible by q. Solve that linear
        // congruence directly; the digits of y are then recovered by ordinary division.
        const U base=((q%8==1?1:5)*q-1)/8;
        for (U y=base; y<power10; y+=q) {
            const U unit=(8*y+1)/q%5;
            if (unit && (r%2==0 || (unit!=1 && unit!=4))) continue;
            Counts &tally=unit?lower:singular;
            Mask mask=accepts(y,r);
            while (mask) {
                unsigned s=__builtin_ctz(mask);
                tally[s] += weighted && unit ? root_weight : 1;
                mask&=mask-1;
            }
        }
        q*=5;
        if (r%2 == 0) root_weight*=5;
    }
    for (unsigned s=0; s<32; ++s)
        std::cout << s << ' ' << lower[s] << ' ' << singular[s] << '\n';
}
