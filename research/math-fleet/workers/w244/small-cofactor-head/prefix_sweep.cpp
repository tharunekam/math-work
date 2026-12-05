#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Integer = std::int64_t;

int power_of_ten(int exponent) {
    int value = 1;
    for (int i = 0; i < exponent; ++i) value *= 10;
    return value;
}

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5) return 1;
    const int places = std::atoi(argv[1]);
    const int last_decade = std::atoi(argv[2]);
    const int chunk_size = std::atoi(argv[3]);
    const bool emit_residual = argc == 5 && std::string(argv[4]) == "--residual";
    if (argc == 5 && !emit_residual) return 1;
    if (places < 3 || places > 9 || last_decade < 2 || last_decade > 6 ||
        chunk_size < 1) return 1;

    const int row_size = power_of_ten(places - 2);
    const int limit = 100 * row_size;
    constexpr int block = 10000;
    std::vector<int> product(std::max(block, 1 + (limit - 1) / block));
    std::vector<int> padded(block);
    product[0] = 1;
    for (std::size_t value = 1; value < product.size(); ++value)
        product[value] = static_cast<int>(value % 10) * product[value / 10];
    for (int value = 1000; value < block; ++value) padded[value] = product[value];

    auto digit_product = [&](int value) {
        if (value < block) return product[value];
        return product[value / block] * padded[value % block];
    };

    int mantissa;
    while (std::cin >> mantissa) {
        if (mantissa < 10 || mantissa > 99) return 2;
        std::vector<Integer> caps(last_decade + 1);
        for (int d = 2; d <= last_decade; ++d)
            if (!(std::cin >> caps[d])) return 2;

        Integer unresolved = 0, first = -1, last = -1;
        std::vector<Integer> first_passes(last_decade + 1), maxima(last_decade + 1);
        const int row_end = (mantissa + 1) * row_size;
        for (int begin = mantissa * row_size; begin < row_end; begin += chunk_size) {
            const int end = std::min(begin + chunk_size, row_end);
            const int length = end - begin;
            std::vector<Integer> changes(length), heads(length);
            std::vector<bool> covered(length);

            for (int d = 2; d <= last_decade; ++d) {
                const int lower = d == 2 ? 1 : power_of_ten(d - 1);
                const int upper = power_of_ten(d);
                Integer band_sum = 0;
                std::fill(changes.begin(), changes.end(), 0);
                for (int q = lower; q < upper; ++q) {
                    int quotient = begin / q;
                    band_sum += digit_product(quotient);
                    // At a multiple of q only this cofactor's quotient changes.
                    for (Integer z = static_cast<Integer>(quotient + 1) * q; z < end; z += q) {
                        changes[z - begin] += digit_product(quotient + 1) - digit_product(quotient);
                        ++quotient;
                    }
                }
                for (int i = 0; i < length; ++i) {
                    band_sum += changes[i];
                    heads[i] += band_sum;
                    maxima[d] = std::max(maxima[d], heads[i]);
                    if (!covered[i] && heads[i] <= caps[d]) {
                        covered[i] = true;
                        ++first_passes[d];
                    }
                }
            }

            for (int i = 0; i < length; ++i) {
                if (covered[i]) continue;
                const int z = begin + i;
                ++unresolved;
                if (first < 0) first = z;
                last = z;
                if (emit_residual) std::cout << z << '\n';
            }
        }

        std::ostream& summary = emit_residual ? std::cerr : std::cout;
        summary << mantissa << ' ' << unresolved << ' ' << first << ' ' << last;
        for (int d = 2; d <= last_decade; ++d)
            summary << ' ' << first_passes[d] << ' ' << maxima[d];
        summary << '\n' << std::flush;
    }
}
