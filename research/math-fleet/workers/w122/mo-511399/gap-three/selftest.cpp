// Arithmetic unit tests and out-of-family positive controls for the census.
#define GAP3_SELF_TEST
#include "census.cpp"
#include <cassert>

int main() {
    const auto primes = primes_through(200100);
    for (U n = 1; n <= 4096; ++n) {
        std::vector<U> expected;
        for (U i=1; i<=n; ++i) if (n%i == 0) expected.push_back(i);
        auto have = divisors(n, primes);
        std::sort(have.begin(), have.end());
        assert(have == expected);
    }
    auto semiprime = divisors(U(99991)*99989, primes);
    std::sort(semiprime.begin(), semiprime.end());
    assert((semiprime == std::vector<U>{1,99989,99991,U(99991)*99989}));
    for (U root : std::array<U,5>{2,65537,1000000007,15000000001,1000000000001}) {
        const Wide square = Wide(root)*root;
        assert(!is_square(square-1) && is_square(square) && !is_square(square+1));
    }
    // a=3, offsets (0,5,12), x=1: the factors are (4,9,16).
    const std::array<int,3> offsets{0,5,12};
    bool integral;
    U a, x;
    assert(check_square_candidate(offsets,0,5,1,1,7,7,a,x,integral) && integral && a==3 && x==1);
    assert(check_square_candidate(offsets,1,0,1,2,6,12,a,x,integral) && integral && a==3 && x==1);
    assert(check_square_candidate(offsets,2,0,1,1,5,5,a,x,integral) && integral && a==3 && x==1);
    // Same pair of roots with nonsquare third factor, nonpositive base, and invalid parities.
    assert(!check_square_candidate({1,5,12},0,5,1,1,7,7,a,x,integral) && integral);
    assert(!check_square_candidate({0,8,15},0,8,1,1,7,7,a,x,integral) && !integral);
    assert(!check_square_candidate(offsets,0,5,1,1,6,7,a,x,integral) && !integral);
    unsigned parsed;
    assert(parse_limit("100000",100000,parsed) && parsed==100000);
    for (auto input : {"0","", "-1", "100001", "100000x", "4294967297"})
        assert(!parse_limit(input,100000,parsed));
    std::cout << "PASS: integer arithmetic, divisors, positive and negative witness controls, CLI bounds\n";
}
