#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>

using Mask = std::uint64_t;

std::vector<unsigned> subsets(int n, int size, bool omitFirst = false) {
    std::vector<unsigned> result;
    for (unsigned s = 0; s < (1u << n); ++s)
        if (std::popcount(s) == size && !(omitFirst && (s & 1))) result.push_back(s);
    return result;
}

int main(int argc, char** argv) {
    const int n = argc == 2 ? std::atoi(argv[1]) : 7;
    if (n < 4 || n > 7) return 2;
    const auto basis = subsets(n, 3, true);
    const auto tetrahedra = subsets(n, 4);
    std::vector<Mask> generator;
    for (auto triple : basis) {
        Mask parity = 0;
        for (std::size_t j = 0; j < tetrahedra.size(); ++j)
            if ((triple & tetrahedra[j]) == triple) parity |= Mask{1} << j;
        generator.push_back(parity);
    }
    std::array<std::vector<Mask>, 8> inside;
    std::array<std::vector<Mask>, 8> histogram;
    std::array<unsigned, 8> bestTemplate{};
    std::array<unsigned, 8> smallest{};
    for (int s = 4; s <= n; ++s) {
        for (auto set : subsets(n,s)) {
            Mask selected = 0;
            for (std::size_t j = 0; j < tetrahedra.size(); ++j)
                if ((set & tetrahedra[j]) == tetrahedra[j]) selected |= Mask{1} << j;
            inside[s].push_back(selected);
        }
        histogram[s].assign(inside[s].size()+1,0);
        smallest[s]=inside[s].size()+1;
    }
    Mask odd = 0;
    const unsigned classes = 1u << basis.size();
    for (unsigned i = 0; i < classes; ++i) {
        const auto gray = i^(i>>1);
        if (i) odd ^= generator[std::countr_zero(i)];
        for (int s = 4; s <= n; ++s) {
            unsigned count=0;
            for (const auto set : inside[s]) count += ((odd & set)==0);
            ++histogram[s][count];
            if (count<smallest[s]) { smallest[s]=count; bestTemplate[s]=gray; }
        }
    }
    for (int s=4; s<=n; ++s) {
        std::cout << "n=" << n << " s=" << s << " classes=" << classes
                  << " compatible_min=" << smallest[s] << " witness_triple_masks=";
        for (unsigned j=0;j<basis.size();++j) if ((bestTemplate[s]>>j)&1) std::cout << basis[j] << ",";
        std::cout << " histogram=";
        Mask weighted=0;
        for (unsigned v=0;v<histogram[s].size();++v) if (histogram[s][v]) {
            std::cout << v << ":" << histogram[s][v] << ",";
            weighted += v*histogram[s][v];
        }
        std::cout << " total_compatible=" << weighted << "\n";
    }
}
