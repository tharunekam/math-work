#include <algorithm>
#include <cmath>
#include <cstdint>
#include <numeric>
#include <random>
#include <vector>

// Coordinate descent only proposes joint selectors. The independent Python
// verifier checks every probability and all 55 exact coefficient inequalities.
extern "C" void price(int n, const int* sizes, const std::int32_t* const* costs,
                      const double* dual, std::uint64_t seed, int runs,
                      const int* previous, int* choices) {
    std::mt19937_64 rng(seed);
    std::vector<int> order(n), state(n);
    std::iota(order.begin(), order.end(), 0);
    for (int trial = 0; trial < runs; ++trial) {
        for (int i = 0; i < n; ++i) {
            bool keep = previous && (trial == 0 || (trial % 3 == 1 && rng() % 100 < 65));
            state[i] = keep ? previous[i] : int(rng() % sizes[i]);
        }
        for (int pass = 0; pass < 18; ++pass) {
            std::shuffle(order.begin(), order.end(), rng);
            bool changed = false;
            for (int i : order) {
                double best = 1e300, old = best;
                int chosen = state[i], ties = 0;
                for (int h = 0; h < sizes[i]; ++h) {
                    double val = 0;
                    for (int j = 0; j < n; ++j) {
                        if (dual[i*n+j] != 0)
                            val += dual[i*n+j] * costs[i*n+j][h*sizes[j] + (i == j ? h : state[j])];
                    }
                    if (h == state[i]) old = val;
                    if (val < best - 1e-7) { best = val; chosen = h; ties = 1; }
                    else if (val <= best + 1e-7 && rng() % ++ties == 0) chosen = h;
                }
                if (old > best + 1e-7) {state[i] = chosen; changed = true;}
            }
            if (!changed) break;
        }
        std::copy(state.begin(),state.end(),choices+trial*n);
    }
}
