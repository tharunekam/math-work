#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using U = std::uint64_t;
constexpr unsigned block = 10000;

unsigned step(unsigned mask, unsigned difference) {
    unsigned out = 0;
    for (int a = 0; a < 10; ++a) {
        if ((mask & (1u << std::min(a, 9-a))) == 0) continue;
        for (int b = 0; b < 10; ++b) {
            if (static_cast<unsigned>(std::abs(a-b)) == difference)
                out |= 1u << std::min(b, 9-b);
        }
    }
    return out;
}

int main() {
    std::array<std::array<unsigned,10>,32> delta{};
    for (unsigned s=0; s<32; ++s)
        for (unsigned d=0; d<10; ++d) delta[s][d] = step(s,d);
    std::array<std::array<bool,block>,32> terminal{};
    for (unsigned s=0; s<32; ++s) {
        for (unsigned word=0; word<block; ++word) {
            auto t = s;
            for (unsigned place : {1000u, 100u, 10u, 1u}) t = delta[t][word/place%10];
            terminal[s][word] = (t & 27u) != 0;
        }
    }
    std::cout << "digits,all_accepted,joint_accepted,joint_ending_one,triangular_residues\n";
    U power10=1, power5=1;
    for (unsigned width=1; width<=10; ++width) {
        power10 *= 10; power5 *= 5;
        std::vector<bool> possible(power5);
        U residue=0;
        for (U j=0; j<power5; ++j) {
            possible[residue] = true;
            residue = (residue + j + 1) % power5;
        }
        U accepted=0, joint=0, ones=0, prefixes=std::max(U(1), power10/block);
        for (U pre=0; pre<prefixes; ++pre) {
            unsigned s=31;
            for (U place=prefixes/10; place>0; place/=10) s=delta[s][pre/place%10];
            if (!s) continue;
            U r=pre*block%power5;
            U last=std::min(U(block),power10);
            for (unsigned suffix=0; suffix<last; ++suffix) {
                if (terminal[s][suffix]) {
                    ++accepted;
                    if (possible[r]) {
                        ++joint;
                        ones += suffix%10 == 1;
                    }
                }
                if (++r==power5) r=0;
            }
        }
        const U triangular=std::count(possible.begin(),possible.end(),true)*(power10/power5);
        std::cout << width << ',' << accepted << ',' << joint << ',' << ones << ',' << triangular << std::endl;
    }
}
