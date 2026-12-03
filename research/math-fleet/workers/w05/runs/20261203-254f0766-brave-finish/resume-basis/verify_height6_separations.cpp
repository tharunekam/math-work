// Independently enumerate protected and opposing masks. Input gives integer
// affordability limits for each (candidate cardinality, minimum exponent).
#include <algorithm>
#include <bit>
#include <iostream>
#include <vector>

int main() {
    int bits, d;
    if (!(std::cin >> bits >> d) || bits < 1 || bits > 20 || d < 2) return 1;
    std::vector<std::vector<int>> limits(6, std::vector<int>(bits));
    for (int k = 1; k <= 5; ++k) {
        for (int i = 0; i < bits; ++i) {
            if (!(std::cin >> limits[k][i])) return 1;
        }
    }
    int end = 1 << bits;
    std::vector<std::vector<int>> opponents(6), protected_masks(6);
    for (int mask = 0; mask < end; ++mask) {
        int weight = std::popcount(static_cast<unsigned>(mask));
        if (weight > 5) continue;
        for (int k = weight; k <= 5; ++k) opponents[k].push_back(mask);
        bool good = true;
        int sum = 0, size = 0;
        for (int i = bits - 1; i >= 0; --i) {
            if (!(mask & (1 << i))) continue;
            sum += 1 << i;
            ++size;
            if (sum > limits[size][i]) {
                good = false;
                break;
            }
        }
        if (good) protected_masks[weight].push_back(mask);
    }
    std::vector<unsigned char> covered(d);
    int missing = d - 1;
    for (int k = 1; k <= 5 && missing > 0; ++k) {
        const auto& options = opponents[k];
        for (int u : protected_masks[k]) {
            auto begin = std::lower_bound(options.begin(), options.end(), u - d + 1);
            auto end_it = std::lower_bound(begin, options.end(), u + d);
            for (auto it = begin; it != end_it; ++it) {
                int diff = std::abs(*it - u);
                if (diff && !covered[diff]) {
                    covered[diff] = 1;
                    --missing;
                }
            }
            if (!missing) break;
        }
    }
    if (missing) {
        for (int v = 1; v < d; ++v) if (!covered[v]) {
            std::cerr << "First missing difference " << v << '\n';
            break;
        }
        return 2;
    }
    std::cout << "Verified all " << d-1 << " positive differences\n";
}
