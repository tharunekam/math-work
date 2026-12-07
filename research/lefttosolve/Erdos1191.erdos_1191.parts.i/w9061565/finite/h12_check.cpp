#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream input(argv[1]);
    std::vector<std::uint32_t> marks;
    std::int64_t mark;
    while (input >> mark) {
        if (mark < 0 || mark > UINT32_MAX / 2 ||
            (!marks.empty() && mark <= marks.back())) return 1;
        marks.push_back(static_cast<std::uint32_t>(mark));
    }
    if (!input.eof() || marks.size() != 4097 || marks.front() != 0) return 1;

    for (bool sums : {false, true}) {
        std::vector<std::uint32_t> pairs;
        pairs.reserve(marks.size() * (marks.size() + 1) / 2);
        for (std::size_t i = 0; i < marks.size(); ++i) {
            for (std::size_t j = 0; j < i + static_cast<int>(sums); ++j) {
                pairs.push_back(sums ? marks[i] + marks[j] : marks[i] - marks[j]);
            }
        }
        std::sort(pairs.begin(), pairs.end());
        if (std::adjacent_find(pairs.begin(), pairs.end()) != pairs.end()) return 1;
        std::cout << (sums ? "distinct unordered sums including doubles " :
                              "distinct positive differences ") << pairs.size() << '\n';
    }

    std::uint64_t numerator = 0, denominator = 1;
    int attaining_level = -1;
    for (int k = 0; k <= 12; ++k) {
        std::uint64_t n = marks[1U << k];
        std::uint64_t d = std::uint64_t(k + 1) << (2 * k);
        if (n * denominator > d * numerator) {
            numerator = n;
            denominator = d;
            attaining_level = k;
        }
    }
    const auto divisor = std::gcd(numerator, denominator);
    std::cout << "marks " << marks.size() << "\nlast " << marks.back()
              << "\nattaining level " << attaining_level
              << "\ncoefficient " << numerator / divisor << '/'
              << denominator / divisor << '\n';
    return 0;
}
