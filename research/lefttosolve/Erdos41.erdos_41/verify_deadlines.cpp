// Independently enumerate every strictly-below-threshold prefix.
// Build: c++ -O3 -std=c++17 verify_deadlines.cpp -o verify_deadlines
// Example: ./verify_deadlines 10 215 512
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <vector>

using Integer = std::uint64_t;

Integer positive_integer(std::string_view text) {
    Integer value = 0;
    const auto [end, error] = std::from_chars(text.data(), text.data() + text.size(), value);
    if (error != std::errc() || end != text.data() + text.size() || value == 0)
        throw std::invalid_argument("expected a positive integer");
    return value;
}

struct Enumerator {
    std::vector<int> budget, prefix;
    std::vector<unsigned char> occupied;
    std::vector<Integer> counts;
    bool first_witness = false;
    std::vector<int> answer;

    void visit() {
        const std::size_t depth = prefix.size();
        if (counts[depth] == std::numeric_limits<Integer>::max())
            throw std::overflow_error("the prefix count exceeds the supported integer range");
        ++counts[depth];
        if (depth == budget.size()) {
            if (first_witness) answer = prefix;
            return;
        }
        const int first = prefix.empty() ? 0 : prefix.back() + 1;
        const int last = prefix.empty() ? 0 : budget[depth];
        std::vector<int> fresh;
        fresh.reserve((depth+1)*(depth+2)/2);
        for (int value = first; value <= last; ++value) {
            prefix.push_back(value);
            fresh.clear();
            bool collision = false;
            for (std::size_t j = 0; j <= depth && !collision; ++j) {
                for (std::size_t i = 0; i <= j; ++i) {
                    const int sum = prefix[i] + prefix[j] + value;
                    if (occupied[sum]) {
                        collision = true;
                        break;
                    }
                    occupied[sum] = true;
                    fresh.push_back(sum);
                }
            }
            if (!collision) visit();
            if (!answer.empty()) return;
            for (int sum : fresh) occupied[sum] = false;
            prefix.pop_back();
        }
    }
};

int main(int argc, char** argv) {
    try {
        if (argc != 4 && (argc != 5 || std::string_view(argv[4]) != "--witness"))
            throw std::invalid_argument("usage: verify_deadlines depth numerator denominator [--witness]");
        const auto n = positive_integer(argv[1]);
        const auto num = positive_integer(argv[2]);
        const auto den = positive_integer(argv[3]);
        Enumerator search;
        search.first_witness = argc == 5;
        for (Integer j = 1; j <= n; ++j) {
            // Use wide arithmetic and reject budgets outside the native index range.
            const auto value = (static_cast<__uint128_t>(num) * j * j * j - (search.first_witness ? 0 : 1)) / den;
            if (value > 715827881)
                throw std::out_of_range("triple sums exceed the supported index range");
            search.budget.push_back(static_cast<int>(value));
        }
        search.occupied.resize(3*search.budget.back()+1);
        search.counts.resize(n+1);
        search.visit();
        if (search.first_witness) {
            if (search.answer.empty()) std::cout << "none";
            for (std::size_t i = 0; i < search.answer.size(); ++i)
                std::cout << (i ? " " : "") << search.answer[i];
            std::cout << '\n';
            return 0;
        }
        for (std::size_t i = 0; i < search.counts.size(); ++i)
            std::cout << (i ? " " : "") << search.counts[i];
        std::cout << '\n';
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
