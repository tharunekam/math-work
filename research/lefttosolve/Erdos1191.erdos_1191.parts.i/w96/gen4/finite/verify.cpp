#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <vector>

using Value = std::uint32_t;

bool all_distinct(std::vector<Value>& values) {
    std::sort(values.begin(), values.end());
    return std::adjacent_find(values.begin(), values.end()) == values.end();
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream source(argv[1]);
    if (!source) return 2;

    std::vector<Value> marks;
    std::int64_t input;
    while (source >> input) {
        // The largest possible pair sum must fit exactly in Value.
        if (input < 0 || input > std::numeric_limits<Value>::max() / 2) return 1;
        marks.push_back(static_cast<Value>(input));
    }
    if (!source.eof() || marks.empty() || !std::is_sorted(marks.begin(), marks.end())) return 1;
    if (std::adjacent_find(marks.begin(), marks.end()) != marks.end()) return 1;

    std::vector<Value> values;
    const std::size_t count = marks.size();
    values.reserve(count * (count + 1) / 2);

    for (std::size_t high = 0; high < count; ++high) {
        for (std::size_t low = 0; low < high; ++low) {
            values.push_back(marks[high] - marks[low]);
        }
    }
    if (!all_distinct(values)) return 1;
    std::cout << "positive_differences=" << values.size() << '\n';

    values.clear();
    for (std::size_t high = 0; high < count; ++high) {
        for (std::size_t low = 0; low <= high; ++low) {
            values.push_back(marks[high] + marks[low]);
        }
    }
    if (!all_distinct(values)) return 1;
    std::cout << "sums_including_doubles=" << values.size() << '\n';
}
