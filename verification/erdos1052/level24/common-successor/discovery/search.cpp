#include <cstdint>
#include <iostream>
#include <vector>
using u64 = std::uint64_t;
int main() {
    constexpr u64 upper = 1000000000;
    std::vector<bool> composite(upper/2+1);
    for (u64 p=3; p*p<=upper; p+=2) {
        if (!composite[p/2])
            for (u64 k=p*p;k<=upper;k+=2*p) composite[k/2]=true;
    }
    u64 total=0;
    for (u64 p=3;p<=upper;p+=2) {
        if (composite[p/2]) continue;
        ++total;
        u64 x=53%p;
        for (unsigned i=0;i<24;++i) x=x*x%p;
        if ((x+3)%p==0) std::cout << p << '\n' << std::flush;
    }
    std::cout << "checked odd primes " << total << '\n';
}
