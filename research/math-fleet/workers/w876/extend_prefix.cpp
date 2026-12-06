// Read the sorted marks through dyadic block 28 as whitespace-separated integers.
// Emit compact JSON for the full prefix through block 31. All arithmetic on
// coordinates stays below 2^32. Bit indices and storage sizes use 64-bit arithmetic.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>

using Marks = std::vector<uint32_t>;

void extend(Marks& marks, unsigned j, unsigned target, unsigned trial_limit) {
    const uint32_t start = uint32_t(1) << j;
    std::vector<uint64_t> used((uint64_t(start) * 2 + 63) / 64);
    auto occupied = [&](uint32_t d) { return used[d / 64] >> (d % 64) & 1; };
    auto remember = [&](uint32_t d) { used[d / 64] |= uint64_t(1) << (d % 64); };
    for (size_t i = 0; i < marks.size(); ++i) {
        if (marks[i] >= start || (i && marks[i] <= marks[i-1]))
            throw std::runtime_error("seed must be sorted, distinct and below the next block");
        for (size_t k = 0; k < i; ++k) {
            const uint32_t d = marks[i] - marks[k];
            if (occupied(d)) throw std::runtime_error("duplicate distance in seed");
            remember(d);
        }
    }

    const size_t goal = marks.size() + target;
    Marks differences;
    differences.reserve(goal);
    std::mt19937 rng(1191 + j);
    for (unsigned t = 0; t < trial_limit && marks.size() < goal; ++t) {
        const uint32_t x = start + (rng() & (start - 1));
        differences.clear();
        for (auto a : marks) {
            const uint32_t d = x >= a ? x-a : a-x;
            if (d == 0 || occupied(d)) break;
            differences.push_back(d);
        }
        if (differences.size() != marks.size()) continue;
        std::sort(differences.begin(), differences.end());
        if (std::adjacent_find(differences.begin(), differences.end()) != differences.end()) continue;
        for (auto d : differences) remember(d);
        marks.push_back(x);
    }
    if (marks.size() != goal) throw std::runtime_error("target not reached");
    std::sort(marks.begin(), marks.end());
}

int main() {
    Marks marks;
    for (uint32_t x; std::cin >> x;) marks.push_back(x);
    if (!std::cin.eof() || marks.size() != 2152 || marks.front() == 0) return 2;
    extend(marks, 29, 773, 8000000);
    extend(marks, 30, 1058, 8000000);
    extend(marks, 31, 1449, 10000000);

    std::cout << "{\"coordinates\":[";
    size_t i = 0;
    for (unsigned j = 0; j <= 31; ++j) {
        if (j) std::cout << ',';
        std::cout << '[';
        const size_t first = i;
        while (i < marks.size() && marks[i] < (uint64_t(1) << (j + 1))) {
            if (i != first) std::cout << ',';
            std::cout << marks[i++];
        }
        std::cout << ']';
    }
    std::cout << "]}\n";
}
