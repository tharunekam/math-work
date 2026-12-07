#include <cstdint>
#include <iostream>

int main() {
    constexpr std::uint64_t modulus = 405585308418049ULL;
    std::uint64_t residue = 1;
    std::uint64_t period = 0;
    std::uint64_t odd = 0;
    do {
        odd += residue & 1;
        const std::uint64_t twice = 2 * residue;
        residue = twice >= modulus ? twice - modulus : twice;
        ++period;
    } while (residue != 1);
    std::cout << "n=" << modulus << " period=" << period << " odd=" << odd
              << " remainder=" << (modulus - 1) % odd << '\n';
}
