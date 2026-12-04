#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr unsigned m = 1U << 14;
    constexpr unsigned mask = m - 1;
    bool first = true;
    std::cout << "cellNext=[";
    for (unsigned t = 1; t < m; t += 2) {
        const unsigned t2 = t*t & mask;
        const unsigned t3 = t*t2 & mask;
        const unsigned a = (t3*t2-3) & mask;
        const unsigned b = (15-5*t3) & mask;
        const unsigned c = (4*t-12) & mask;
        std::vector<unsigned> z;
        for (unsigned k = 0; k < m; ++k) {
            const unsigned u = k*k & mask;
            if (((((a*u+b) & mask)*u+c) & mask) == 0) {
                z.push_back((2*a*u+b) & mask);
            }
        }
        std::sort(z.begin(),z.end());
        z.erase(std::unique(z.begin(),z.end()),z.end());
        for (unsigned w : z) {
            if (!first) std::cout << ", ";
            first = false;
            std::cout << '[' << t << ", " << w << ']';
        }
    }
    std::cout << "];\n";
}
