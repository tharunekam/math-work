#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <string>

int main() {
    const int bound = 999;
    mpz_class X;
    mpz_ui_pow_ui(X.get_mpz_t(), 10, 12);
    const mpz_class X3 = X * X * X;
    unsigned long long examined = 0, squares = 0;
    for (int c = -bound; c <= bound; ++c) {
        for (int b = -bound; b <= bound; ++b) {
            if (b == 0) continue;
            for (const int a : std::array<int,3>{4,10,20}) {
                if ((a + b + c) % 3 != 0) continue;
                mpz_class n = (a * X3 + b * X + c) / 3;
                mpz_class m = n * (n + 1) / 2;
                const std::string input = m.get_str();
                std::string output;
                for (std::size_t i=1; i<input.size(); ++i) {
                    output.push_back(char('0' + std::abs(input[i]-input[i-1])));
                }
                mpz_class value(output.empty() ? "0" : output, 10);
                mpz_class disc = 8 * value + 1;
                ++examined;
                if (mpz_perfect_square_p(disc.get_mpz_t())) {
                    ++squares;
                    std::cout << a << ' ' << b << ' ' << c << ' ' << value << '\n';
                }
            }
        }
    }
    std::cout << "tested=" << examined << " square_values=" << squares << '\n';
}
