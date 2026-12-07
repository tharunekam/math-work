#include <cstdint>
#include <iostream>

int main() {
    // An odd prime dividing (2^13)^(2^8)+1 lies in the class 1 modulo 512.
    constexpr std::uint64_t maximum = UINT32_MAX;
    for (std::uint64_t q = 513; q <= maximum; q += 512) {
        std::uint64_t residue = 8192 % q;
        for (unsigned j = 0; j < 8; ++j) {
            // Both factors are less than 2^32 throughout this scan.
            residue = residue * residue % q;
        }
        if (residue == q - 1) std::cout << q << '\n';
    }
}
