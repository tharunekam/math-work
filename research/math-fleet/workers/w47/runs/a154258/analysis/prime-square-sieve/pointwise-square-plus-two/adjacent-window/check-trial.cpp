#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    assert(argc == 2);
    constexpr std::uint32_t limit = 2000000;
    std::vector<bool> composite(limit+1);
    composite[0] = composite[1] = true;
    std::vector<std::uint32_t> primes;
    for (std::uint32_t p=2; p<=limit; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        if (static_cast<std::uint64_t>(p)*p <= limit)
            for (std::uint32_t x=p*p; x<=limit; x+=p) composite[x] = true;
    }
    std::ifstream input(argv[1]);
    assert(input);
    std::string indices, part;
    while (input >> part) indices += part;
    const std::string alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    std::array<std::uint64_t,64> fib = {0,1};
    for (int i=2; i<64; ++i) fib[i] = fib[i-1]+fib[i-2];
    std::size_t rank=0;
    std::uint64_t dp=0, last_p=0;
    for (const auto m : primes) {
        if (m<23) continue;
        const auto i = alphabet.find(indices.at(2*rank)), j=alphabet.find(indices.at(2*rank+1));
        assert(i<64 && j<64 && i>1 && j>1 && (fib[i]&1) && (fib[j]&1));
        const std::uint64_t n = static_cast<std::uint64_t>(m)*m + 2;
        assert(fib[j] <= m && fib[i]+fib[j]*fib[j] < n);
        const std::uint64_t p=n-fib[i]-fib[j]*fib[j];
        assert((p&1) && static_cast<std::uint64_t>(m-1)*(m-1)<p && p<n-2 && p>last_p);
        for (const auto q : primes) {
            if (static_cast<std::uint64_t>(q)*q>p) break;
            assert(p%q!=0);
            ++dp;
        }
        last_p=p; ++rank;
    }
    assert(rank==148925 && 2*rank==indices.size());
    std::cout << "{\"root_count\":" << rank << ",\"all_prime_divisor_trials\":" << dp
              << ",\"last_residual\":" << last_p << ",\"strict_square_interval\":true}\n";
}
