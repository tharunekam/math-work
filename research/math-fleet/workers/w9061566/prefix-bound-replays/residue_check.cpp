// Check short-prefix obstructions using only exact unordered-pair counts.
// Build: c++ -std=c++17 -O3 residue_check.cpp -o residue_check
// Run:   ./residue_check 27 120 1 [328]  (size, horizon, ordered cap, target)
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {
constexpr int default_target = 328;
using Counts = std::array<int, 5>;

struct ProfileTable {
    int modulus, radix, target;
    std::vector<std::int8_t> last_budget;

    ProfileTable(int modulus_, int size, int total_budget, int target_)
        : modulus(modulus_), radix(total_budget + 1), target(target_) {
        int slots = 1;
        for (int i = 1; i < modulus; ++i) slots *= radix;
        last_budget.assign(slots, -1);
        Counts occupation{};
        enumerate(occupation, 0, size);
        // For each lower requirement, retain the best feasible last budget
        // over all profiles that dominate that requirement in the other classes.
        for (int stride = 1; stride < slots; stride *= radix) {
            for (int index = slots - 1; index >= 0; --index) {
                if ((index / stride) % radix + 1 < radix) {
                    last_budget[index] = std::max(last_budget[index],
                                                  last_budget[index + stride]);
                }
            }
        }
    }

    int index(const Counts& counts) const {
        int key = 0;
        for (int i = modulus - 2; i >= 0; --i) key = key * radix + counts[i];
        return key;
    }

    void enumerate(Counts& occupation, int class_index, int remaining) {
        if (class_index + 1 < modulus) {
            for (int value = 0; value <= remaining; ++value) {
                occupation[class_index] = value;
                enumerate(occupation, class_index + 1, remaining - value);
            }
            return;
        }
        occupation[class_index] = remaining;
        Counts budget{};
        for (int i = 0; i < modulus; ++i) {
            for (int j = 0; j <= i; ++j) {
                int pairs = i == j ? occupation[i] * (occupation[i] + 1) / 2
                                   : occupation[i] * occupation[j];
                budget[(i + j) % modulus] += pairs;
            }
        }
        for (int i = 0; i < modulus; ++i) {
            budget[i] -= (target - i) / modulus + 1;
            if (budget[i] < 0) return;
        }
        auto& best = last_budget[index(budget)];
        best = std::max<int>(best, budget[modulus - 1]);
    }

    bool admits(const Counts& spent) const {
        return last_budget[index(spent)] >= spent[modulus - 1];
    }
};

struct Search {
    int size, horizon, target, total_budget;
    bool ordered_cap;
    std::vector<ProfileTable> tables;
    std::array<Counts, 6> spent{};
    std::vector<int> ordered_counts;
    std::array<int, 64> points{};
    int total_spent = 0, furthest_gap = 0;
    std::uint64_t visits = 0, admitted = 0, survivors = 0;

    Search(int size_, int horizon_, int target_, bool cap_)
        : size(size_), horizon(horizon_), target(target_),
          total_budget(size * (size + 1) / 2 - target - 1),
          ordered_cap(cap_), ordered_counts(2 * target + 1) {
        for (int m = 2; m <= 5; ++m) tables.emplace_back(m, size, total_budget, target);
    }

    void adjust_spent(int sum, int delta) {
        for (int m = 2; m <= 5; ++m) spent[m][sum % m] += delta;
    }

    void append(int depth, int point, int gap) {
        ++visits;
        if (ordered_cap) {
            if (ordered_counts[2 * point] >= 7) return;
            for (int i = 0; i < depth; ++i)
                if (ordered_counts[point + points[i]] >= 6) return;
        }
        // Each mixed pair has multiplicity two and the diagonal has one.
        // A repeated sum or a sum outside the target consumes one unordered pair.
        std::array<int, 64> lost{};
        int lost_count = 0;
        for (int i = 0; i < depth; ++i) {
            int sum = point + points[i];
            if (ordered_counts[sum] || sum > target) lost[lost_count++] = sum;
            ordered_counts[sum] += 2;
        }
        if (ordered_counts[2 * point] || 2 * point > target)
            lost[lost_count++] = 2 * point;
        ++ordered_counts[2 * point];

        if (total_spent + lost_count <= total_budget) {
            for (int i = 0; i < lost_count; ++i) adjust_spent(lost[i], 1);
            total_spent += lost_count;
            bool possible = true;
            for (const auto& table : tables)
                possible = possible && table.admits(spent[table.modulus]);
            if (possible) {
                ++admitted;
                points[depth] = point;
                while (gap <= horizon && ordered_counts[gap]) ++gap;
                furthest_gap = std::max(furthest_gap, gap);
                if (gap > horizon) {
                    ++survivors;
                } else if (depth + 1 < size) {
                    for (int next = point + 1; next <= gap; ++next)
                        append(depth + 1, next, gap);
                }
            }
            for (int i = 0; i < lost_count; ++i) adjust_spent(lost[i], -1);
            total_spent -= lost_count;
        }
        --ordered_counts[2 * point];
        for (int i = 0; i < depth; ++i) ordered_counts[point + points[i]] -= 2;
    }
};
} // namespace

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5) return 2;
    int size = std::atoi(argv[1]), horizon = std::atoi(argv[2]), cap = std::atoi(argv[3]);
    int target = argc == 5 ? std::atoi(argv[4]) : default_target;
    if (size < 1 || size > 63 || target < 5 || horizon < 0 || horizon > target ||
        (cap != 0 && cap != 1)) return 2;
    int budget = size * (size + 1) / 2 - target - 1;
    if (budget < 0 || budget > 80) return 2;
    Search search(size, horizon, target, bool(cap));
    search.append(0, 0, 0); // Zero is forced by coverage at the origin.
    std::cout << "{\"size\":" << size << ",\"horizon\":" << horizon
              << ",\"use_ordered_cap\":" << cap << ",\"visits\":" << search.visits
              << ",\"admitted_prefixes\":" << search.admitted
              << ",\"survivors\":" << search.survivors
              << ",\"maximum_gap_capped_at_horizon_plus_one\":" << search.furthest_gap
              << "}\n";
}
