#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Marks = std::vector<int>;
using Collision = std::array<int, 4>;

struct Difference {
    int value;
    int left;
    int right;
};

std::vector<Difference> originalDifferences(const Marks& marks) {
    std::vector<Difference> table;
    table.reserve(marks.size() * (marks.size() - 1) / 2);
    for (int right = 1; right < static_cast<int>(marks.size()); ++right) {
        if (marks[right] <= marks[right - 1]) throw std::invalid_argument("Marks out of order");
        for (int left = 0; left < right; ++left) {
            table.push_back({marks[right] - marks[left], left, right});
        }
    }
    std::sort(table.begin(), table.end(), [](const Difference& a, const Difference& b) {
        return a.value < b.value;
    });
    for (std::size_t i = 1; i < table.size(); ++i) {
        if (table[i - 1].value == table[i].value) throw std::invalid_argument("Repeated difference");
    }
    return table;
}

std::vector<int> coverSecondCuts(const Marks& marks, const std::vector<Difference>& table,
                                 int cut, int shift, std::ostream& certificate) {
    std::vector<int> remaining;
    for (int q = cut + 1; q < static_cast<int>(marks.size()); ++q) {
        if (marks[q] - marks[q - 1] > 1) remaining.push_back(q);
    }
    for (int i = 0; i < cut; ++i) {
        for (int j = cut; j < static_cast<int>(marks.size()); ++j) {
            const int target = marks[j] - marks[i] - shift;
            const auto hit = std::lower_bound(table.begin(), table.end(), target,
                [](const Difference& d, int value) { return d.value < value; });
            if (hit == table.end() || hit->value != target) continue;

            const int u = hit->left;
            const int v = hit->right;
            if (u < cut && cut <= v) continue;  // Both original differences would change.

            // After the first cut, the two differences coincide. At the second cut they
            // stay equal whenever both differences change by the same amount.
            auto end = std::remove_if(remaining.begin(), remaining.end(), [&](int q) {
                bool firstCrosses = i < q && q <= j;
                bool secondCrosses = u < q && q <= v;
                return firstCrosses == secondCrosses;
            });
            if (end != remaining.end()) {
                certificate << cut << ',' << shift << ',' << i << ',' << j << ',' << u << ',' << v << '\n';
                remaining.erase(end, remaining.end());
            }
            if (remaining.empty()) return remaining;
        }
    }
    return remaining;
}

std::optional<Collision> repeatedDifference(const Marks& marks) {
    std::unordered_map<int, std::pair<int, int>> seen;
    for (int j = 1; j < static_cast<int>(marks.size()); ++j) {
        for (int i = 0; i < j; ++i) {
            auto [previous, fresh] = seen.try_emplace(marks[j] - marks[i], i, j);
            if (!fresh) return Collision{i, j, previous->second.first, previous->second.second};
        }
    }
    return std::nullopt;
}

int main(int argc, char** argv) {
    if (argc != 4) {
        std::cerr << "Usage: h11-two-cut marks.txt cover.csv residual.csv\n";
        return 2;
    }
    std::ifstream input(argv[1]);
    Marks marks;
    int value;
    while (input >> value) marks.push_back(value);
    if (!input.eof() || marks.size() != 2049 || marks.front() != 0) return 2;
    const auto table = originalDifferences(marks);
    std::ofstream cover(argv[2]), residual(argv[3]);
    if (!cover || !residual) return 2;
    cover << "cut,shift,i,j,u,v\n";
    residual << "cut,shift,second_cut,second_shift,i,j,u,v\n";

    int firstChoices = 0, residualCuts = 0, residualChoices = 0, valid = 0;
    std::int64_t total = 0;
    for (int cut = 1; cut <= 8; ++cut) {
        for (int shift = 1; shift < marks[cut] - marks[cut - 1]; ++shift) {
            ++firstChoices;
            // Sum of the upper bounds on all positive shifts at q > cut.
            total += marks.back() - marks[cut] - (static_cast<int>(marks.size()) - 1 - cut);
            Marks afterFirst = marks;
            for (std::size_t j = cut; j < marks.size(); ++j) afterFirst[j] -= shift;
            const auto remaining = coverSecondCuts(marks, table, cut, shift, cover);
            for (int q : remaining) {
                ++residualCuts;
                Marks shifted = afterFirst;
                for (int amount = 1; amount < marks[q] - marks[q - 1]; ++amount) {
                    ++residualChoices;
                    for (std::size_t j = q; j < marks.size(); ++j) --shifted[j];
                    auto witness = repeatedDifference(shifted);
                    if (witness) {
                        residual << cut << ',' << shift << ',' << q << ',' << amount;
                        for (int index : *witness) residual << ',' << index;
                        residual << '\n';
                    } else {
                        ++valid;
                        std::cout << cut << ',' << shift << ',' << q << ',' << amount << '\n';
                    }
                }
            }
        }
    }
    std::cerr << "First options=" << firstChoices << " two-cut positive shortenings=" << total
              << " potentially repairing cut positions=" << residualCuts
              << " remaining amounts=" << residualChoices << " valid=" << valid << '\n';
    return cover && residual ? 0 : 1;
}
