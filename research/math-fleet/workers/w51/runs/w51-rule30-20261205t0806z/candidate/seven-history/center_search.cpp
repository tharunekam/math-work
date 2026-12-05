#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

int main(int argc, char **argv) {
    const unsigned limit = argc > 1 ? std::strtoul(argv[1], nullptr, 10) : 1000000;
    std::vector<std::uint64_t> row(2 + (2 * limit + 1) / 64);
    row[0] = 1;
    unsigned recent = 0;
    for (unsigned t = 0; t <= limit; ++t) {
        auto bit = [&](unsigned k) { return unsigned((row[k / 64] >> (k % 64)) & 1); };
        if (t >= 7 && recent == 0 && bit(t+1) == 0) {
            std::cout << t << " " << bit(t) << "\n";
            return 0;
        }
        recent = (2 * recent + bit(t)) & 127;
        for (unsigned j = (2 * t + 2) / 64; j > 0; --j) {
            const auto x = row[j], l = row[j-1];
            row[j] = ((x << 2) | (l >> 62)) ^ ((x << 1) | (l >> 63) | x);
        }
        row[0] = (row[0] << 2) ^ ((row[0] << 1) | row[0]);
    }
    std::cout << "No witness through " << limit << "\n";
}
