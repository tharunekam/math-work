#include <cstdint>
#include <cstdlib>
#include <iostream>

// Every odd prime dividing b^64+1 is 1 mod 128, since b has order 128.
static bool divides_layer(uint64_t base, uint64_t modulus) {
    uint64_t residue = base % modulus;
    for (unsigned j = 0; j < 6; ++j) {
        residue = static_cast<__uint128_t>(residue) * residue % modulus;
    }
    return residue == modulus - 1;
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    const uint64_t maximum = std::strtoull(argv[1], nullptr, 10);
    for (uint64_t q = 129; q <= maximum; q += 128) {
        for (uint64_t p : {13313, 39937}) {
            if (divides_layer(p, q)) std::cout << p << ' ' << q << std::endl;
        }
    }
}
