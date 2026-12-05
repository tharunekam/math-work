#include <charconv>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

static bool parse_unsigned(const std::string& token, unsigned& value) {
    const auto* last = token.data() + token.size();
    const auto result = std::from_chars(token.data(), last, value);
    return result.ec == std::errc{} && result.ptr == last;
}

// Input follows the Rokicki–Dogon coordinate file format, with one ruler on each line.
int main() {
    std::string line;
    while (std::getline(std::cin, line)) {
        const auto colon = line.find(':');
        if (colon == std::string::npos) return 1;
        std::istringstream header(line.substr(0, colon)), data(line.substr(colon + 1));
        unsigned count, length;
        std::string count_token, length_token, extra;
        if (!(header >> count_token >> length_token) || header >> extra ||
            !parse_unsigned(count_token, count) || !parse_unsigned(length_token, length) ||
            count < 2) return 2;
        std::vector<unsigned> marks;
        for (std::string token; data >> token;) {
            unsigned value;
            if (!parse_unsigned(token, value) || value > length || marks.size() >= count) return 3;
            if (!marks.empty() && marks.back() >= value) return 4;
            marks.push_back(value);
        }
        if (!data.eof() || marks.size() != count || marks.front() != 0 ||
            marks.back() != length) return 3;
        std::vector<std::uint64_t> seen(length / 64u + 1u);
        std::uint64_t checked = 0;
        for (std::size_t j = 1; j < marks.size(); ++j) {
            for (std::size_t i = 0; i < j; ++i) {
                const auto diff = marks[j] - marks[i];
                auto& word = seen[diff / 64u];
                const auto mask = std::uint64_t{1} << (diff % 64u);
                if (word & mask) return 5;
                word |= mask;
                ++checked;
            }
        }
        std::cout << count << ' ' << length << ' ' << checked << '\n';
    }
    return std::cin.bad() ? 6 : 0;
}
