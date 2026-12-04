// Enumerate all possible polynomial identities for f(X)=aX+c in the supplied box.
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Integer = std::int64_t;
using Wide = __int128_t;

struct Transition {
    int last;
    Integer signed_sum;
};
struct Seed {
    Integer c;
    int last;
    Integer square;
};

template <typename Action>
void walk(Integer word, int current, Integer weight, Integer sum, const Action& action) {
    if (!word) {
        action(Transition{current,sum});
        return;
    }
    int jump = word % 10;
    if (current >= jump)
        walk(word/10, current-jump, 10*weight, sum+weight*jump, action);
    if (jump && current+jump <= 9)
        walk(word/10, current+jump, 10*weight, sum-weight*jump, action);
}

bool power_ratio(Wide numerator, Wide denominator) {
    if (numerator <= 0) return false;
    while (numerator % 10 == 0) numerator /= 10;
    while (denominator % 10 == 0) denominator /= 10;
    return numerator == denominator;
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    Integer aa = std::atoll(argv[1]);
    Integer cc = std::atoll(argv[2]);
    if (aa < 1 || cc < 0 || aa > 1000000 || cc > 1000000) return 2;
    std::vector<Seed> seeds;
    for (Integer c=0; c<=cc; ++c) {
        for (int unit=0; unit<10; ++unit) {
            walk(c*(c+1)/2, unit, 1, 0, [&](Transition endpoint) {
                Integer constant = 9-8*unit + 80*endpoint.signed_sum;
                if (constant <= 0) return;
                Integer t = std::sqrt(static_cast<long double>(constant));
                while ((t+1)*(t+1) <= constant) ++t;
                while (t*t > constant) --t;
                if (t*t == constant) seeds.push_back({c,endpoint.last,constant});
            });
        }
    }
    Integer tested=0, hits=0;
    for (Integer a=1; a<=aa; ++a) {
        std::array<std::vector<Transition>,10> high;
        for (int first=0; first<10; ++first)
            walk(5*a*a, first, 1, 0, [&](Transition endpoint) {
                if (endpoint.last) high[first].push_back(endpoint);
            });
        for (const Seed& seed: seeds) {
            walk(5*a*(2*seed.c+1), seed.last, 1, 0, [&](Transition mid) {
                for (Transition top: high[mid.last]) {
                    ++tested;
                    Wide beta = 2 * static_cast<Wide>(mid.signed_sum) * mid.signed_sum
                                - static_cast<Wide>(seed.square)*top.signed_sum;
                    if (power_ratio(beta, static_cast<Wide>(seed.square)*top.last)) {
                        ++hits;
                        std::cerr << "candidate " << a << " " << seed.c << " " << seed.square
                                  << " " << mid.signed_sum << " " << top.signed_sum
                                  << " " << top.last << "\n";
                    }
                }
            });
        }
    }
    std::cout << "{\n  \"max_a\": " << aa << ",\n  \"max_c\": " << cc
              << ",\n  \"low_states\": " << seeds.size() << ",\n  \"indices\": " << aa*(cc+1)
              << ",\n  \"complete_sign_paths\": " << tested << ",\n  \"candidates\": "
              << hits << "\n}\n";
}
