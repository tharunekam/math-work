// Check the odd- and even-input Fibonacci shifts against a shared exact odd-prime sieve.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using std::vector;

// Implemented by odd-search/odd_segments.cpp at its recorded Git blob.
vector<U> trial_divisors(U high);
bool odd_prime(U value, const vector<U>& primes);
vector<U> shifts(U high, bool even_inputs);
vector<U> sieve(U start, U end, const vector<U>& primes);
U slice(const vector<U>& bits, U at, U offset);

U low_bits(U count) {
    return count == 64 ? ~U(0) : (U(1) << count) - 1;
}

struct InputParity {
    bool even;
    U begin, end;
    vector<U> offsets;
    std::size_t first_large;
    U small_hits = 0, large_hits = 0, missing = 0;
    U largest_minimum_shift = 0, first_maximizer = 0;

    InputParity(U lo, U hi, bool even_inputs, U small)
        : even(even_inputs),
          begin(even ? (lo+1)/2 : lo/2),
          end(even ? hi/2+1 : (hi+1)/2),
          offsets(shifts(hi,even)),
          first_large(std::upper_bound(offsets.begin(),offsets.end(),small)-offsets.begin()) {}

    void check_word(U index, U width, U padded, const vector<U>& bits,
                    const vector<U>& primes) {
        const U left = std::max(begin,index);
        const U right = std::min(end,index+width);
        if (left >= right) return;
        U alive = low_bits(right-index) & ~low_bits(left-index);
        for (std::size_t j=0; j<first_large && alive; ++j)
            alive &= ~slice(bits,index-padded,offsets[j]);
        small_hits += right-left-std::popcount(alive);
        while (alive) {
            const U n = 2*(index+std::countr_zero(alive)) + U(!even);
            alive &= alive-1;
            bool represented=false;
            for (std::size_t j=first_large; j<offsets.size(); ++j) {
                const U shift = 2*offsets[j]-U(even);
                if (shift+3 > n) break;
                if (!odd_prime(n-shift,primes)) continue;
                represented=true;
                ++large_hits;
                if (shift > largest_minimum_shift) {
                    largest_minimum_shift=shift;
                    first_maximizer=n;
                }
                break;
            }
            if (!represented) {
                ++missing;
                std::cout << "UNCOVERED " << n << '\n';
            }
        }
    }
};

int main(int argc,char** argv) {
    if (argc!=3 && argc!=4) return 2;
    const U lo=std::stoull(argv[1]), hi=std::stoull(argv[2]);
    if (lo<5 || hi<lo || hi>3000000000000ULL) return 2;
    const U small=argc==4 ? std::stoull(argv[3]) : (U(1)<<18);
    if (small>(U(1)<<18)) return 2;
    const auto primes=trial_divisors(hi);
    std::array<InputParity,2> parities = {InputParity(lo,hi,true,small),InputParity(lo,hi,false,small)};
    const U begin=lo/2,end=hi/2+1,segment_size=U(1)<<21;
    for (U first=begin;first<end;first+=segment_size) {
        const U last=std::min(end,first+segment_size);
        const U padded=first>small ? first-small : 0;
        const auto bits=sieve(padded,last,primes);
        for(U i=first;i<last;i+=64) {
            const U width=std::min<U>(64,last-i);
            for(auto& p : parities) p.check_word(i,width,padded,bits,primes);
        }
    }
    bool good=true;
    for(const auto& p : parities) {
        const U count=p.end-p.begin;
        good &= !p.missing && count==p.small_hits+p.large_hits;
        std::cout << "low=" << lo << " high=" << hi << " parity=" << (p.even?"even":"odd")
                  << " count=" << count << " small_hits=" << p.small_hits
                  << " large_hits=" << p.large_hits << " uncovered=" << p.missing
                  << " largest_large_minimum_shift=" << p.largest_minimum_shift
                  << " first_maximizer=" << p.first_maximizer << '\n';
    }
    return good ? 0 : 1;
}
