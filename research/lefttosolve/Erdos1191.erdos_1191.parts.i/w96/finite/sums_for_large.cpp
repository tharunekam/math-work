#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
int main() {
    std::vector<std::uint32_t> marks;
    std::uint32_t value;
    while (std::cin >> value) marks.push_back(value);
    std::vector<std::uint64_t> sums;
    sums.reserve(marks.size() * (marks.size() + 1) / 2);
    for (std::size_t i = 0; i < marks.size(); ++i) {
        for (std::size_t j = i; j < marks.size(); ++j) {
            sums.push_back(std::uint64_t(marks[i]) + marks[j]);
        }
    }
    std::sort(sums.begin(), sums.end());
    if (std::adjacent_find(sums.begin(), sums.end()) != sums.end()) return 1;
    std::cout << marks.size() << " marks and " << sums.size() << " distinct unordered sums including doubles\n";
}
