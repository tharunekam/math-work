#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

int main(int argc, char** argv) {
    for (int width = 3; width <= (argc > 1 ? std::atoi(argv[1]) : 6); ++width) {
        int modulus = 1;
        int lifts = 1;
        for (int i = 0; i < width; ++i) {
            modulus *= 5;
            lifts *= 2;
        }
        const int limit = modulus * lifts;
        std::vector<int> internal(limit), histogram(modulus), touched(lifts);
        for (int x = 0; x < limit; ++x) {
            int pending = x;
            int val = 0;
            for (int i = 1, power = 10; i < width; ++i, power *= 10) {
                const int low = pending % 10;
                pending /= 10;
                val += power * std::abs(low - pending % 10);
            }
            internal[x] = val % modulus;
        }
        // Complementing every digit preserves the gaps and permutes the residues and lifts.
        for (int d = 0; d < 5; ++d) {
            int best = 0, best_a = 0, best_b = 0;
            for (int a = 0; a < modulus; ++a) {
                for (int j = 0, x = a; j < lifts; ++j, x += modulus) {
                    const int b = (internal[x] + std::abs(d - x%10)) % modulus;
                    touched[j] = b;
                    if (++histogram[b] > best) {
                        best = histogram[b];
                        best_a = a;
                        best_b = b;
                    }
                }
                for (int b : touched) histogram[b] = 0;
            }
            std::cout << width << ',' << d << ',' << best << ',' << best_a << ',' << best_b << std::endl;
        }
    }
}
