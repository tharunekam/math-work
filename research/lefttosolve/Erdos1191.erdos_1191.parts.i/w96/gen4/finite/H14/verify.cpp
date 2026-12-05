#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <vector>

using Value = std::uint64_t;
constexpr std::size_t modulus = 1024;

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream file(argv[1]);
    if (!file) return 2;
    std::int64_t input;
    std::vector<Value> marks;
    std::vector<std::vector<Value>> buckets(modulus);
    while (file >> input) {
        if (input < 0) return 1;
        Value x = static_cast<Value>(input);
        if (!marks.empty() && x <= marks.back()) return 1;
        marks.push_back(x);
        buckets[x % modulus].push_back(x);
    }
    if (!file.eof() || marks.empty()) return 1;
    std::uint64_t n = marks.size();
    for (bool sums : {false, true}) {
        std::vector<Value> shard;
        std::uint64_t checked = 0;
        std::size_t maximum = 0;
        for (std::size_t residue = 0; residue < modulus; ++residue) {
            shard.clear();
            for (auto low : marks) {
                auto partner = sums ? (residue + modulus - low % modulus) % modulus
                                    : (low % modulus + residue) % modulus;
                for (auto high : buckets[partner]) {
                    if (high < low || (high == low && !sums)) continue;
                    // Input marks are bounded by the signed 64-bit maximum, so
                    // both the sum and difference fit in unsigned 64 bits.
                    Value value = sums ? high + low : high - low;
                    if (value % modulus != residue) return 1;
                    shard.push_back(value);
                }
            }
            std::sort(shard.begin(), shard.end());
            if (std::adjacent_find(shard.begin(), shard.end()) != shard.end()) return 1;
            checked += shard.size();
            maximum = std::max(maximum, shard.size());
        }
        Value expected = sums ? n * (n+1)/2 : n*(n-1)/2;
        if (checked != expected) return 1;
        std::cout << (sums ? "sums_including_doubles" : "positive_differences")
                  << '=' << checked << '\n';
        std::cout << (sums ? "largest_sum_shard" : "largest_difference_shard")
                  << '=' << maximum << '\n';
    }
}
