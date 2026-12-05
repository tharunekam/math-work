#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string_view>
#include <vector>

using Value = std::uint64_t;
constexpr std::size_t modulus = 1024;

bool verify(const std::vector<Value>& marks, const std::vector<std::vector<Value>>& buckets,
            bool sums, std::string_view label) {
    const Value largest = sums ? 2 * marks.back() : marks.back();
    std::vector<Value> bits(1 + largest / (64 * modulus));
    Value total = 0;
    for (std::size_t residue = 0; residue < modulus; ++residue) {
        std::fill(bits.begin(), bits.end(), 0);
        for (Value low : marks) {
            const std::size_t other = sums ? (residue + modulus - low % modulus) % modulus
                                            : (low % modulus + residue) % modulus;
            const auto& group = buckets[other];
            auto first = sums ? std::lower_bound(group.begin(), group.end(), low)
                              : std::upper_bound(group.begin(), group.end(), low);
            for (auto it = first; it != group.end(); ++it) {
                const Value value = sums ? *it + low : *it - low;
                if (value % modulus != residue) return false;
                const Value quotient = value / modulus;
                auto& word = bits[quotient / 64];
                const Value bit = Value{1} << (quotient % 64);
                if (word & bit) return false;
                word |= bit;
                ++total;
            }
        }
    }
    const Value n = marks.size();
    const Value expected = sums ? n * (n + 1) / 2 : n * (n - 1) / 2;
    if (total != expected) return false;
    std::cout << label << '=' << total << '\n'
              << label << "_bitset_bytes=" << bits.size() * sizeof(Value) << '\n';
    return true;
}

int main() {
    std::vector<Value> marks;
    std::vector<std::vector<Value>> groups(modulus);
    std::int64_t input;
    while (std::cin >> input) {
        if (input < 0) return 1;
        const auto x = static_cast<Value>(input);
        if (!marks.empty() && marks.back() >= x) return 1;
        marks.push_back(x);
        groups[x % modulus].push_back(x);
    }
    if (!std::cin.eof() || marks.empty()) return 1;
    if (!verify(marks, groups, false, "positive_differences")) return 1;
    if (!verify(marks, groups, true, "unordered_sums_including_doubles")) return 1;
    return 0;
}
