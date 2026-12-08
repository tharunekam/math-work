// Enumerate all prime factors in a prefix of the two exact order progressions.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Wide = __uint128_t;

struct SievePrime { unsigned p, root; };

// root solves step*k+1 = 0 (mod p); step is a power of two.
std::vector<SievePrime> sieve_primes(Word limit, unsigned step) {
    unsigned top = static_cast<unsigned>(std::sqrt(static_cast<long double>(limit)));
    while (Word(top+1)*(top+1) <= limit) ++top;
    std::vector<bool> composite(top+1);
    std::vector<SievePrime> primes;
    for (unsigned p=3; p<=top; p+=2) {
        if (composite[p]) continue;
        for (Word j=Word(p)*p; j<=top; j+=2*p) composite[j]=true;
        unsigned root=p-1;
        for (unsigned d=step; d>1; d/=2) root=(root+(root%2)*p)/2;
        primes.push_back({p,root});
    }
    return primes;
}

int main(int argc, char** argv) {
    if (argc!=4) return 2;
    const unsigned e=std::stoul(argv[1]);
    const Word first=std::stoull(argv[2]), last=std::stoull(argv[3]);
    if (!e || e>1024 || (e&(e-1)) || first==0 || last<first || last>(Word(1)<<34)) return 2;
    const unsigned step=2*e;
    const auto primes=sieve_primes(last*step+1,step);
    constexpr Word segment=1U<<20;
    Word count=0, second_count=0, hits=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:count,second_count,hits)
    for (Word block=0; block<=(last-first)/segment; ++block) {
        const Word begin=first+block*segment, end=std::min(last+1,begin+segment);
        std::vector<unsigned char> composite(end-begin,0);
        for (const auto [p,root] : primes) {
            if (Word(p)*p>(end-1)*step+1) break;
            Word start=begin+(root+p-begin%p)%p;
            if (start*step+1==p) start+=p;
            for (Word k=start;k<end;k+=p) composite[k-begin]=1;
        }
        for (Word k=begin;k<end;++k) {
            if (composite[k-begin]) continue;
            ++count;
            const Word q=k*step+1;
            Word x=17%q;
            for (unsigned d=e;d>1;d/=2) x=Wide(x)*x%q;
            unsigned exponent=0;
            if (x==q-1) exponent=e;
            if (k%2==0) {
                ++second_count;
                if (Wide(x)*x%q==q-1) exponent=2*e;
            }
            if (exponent) {
                ++hits;
                #pragma omp critical
                std::cout<<"exponent="<<exponent<<" prime="<<q<<std::endl;
            }
        }
    }
    std::cout<<"step="<<step<<" first_k="<<first<<" last_k="<<last
             <<" limit="<<last*step+1<<" first_primes="<<count
             <<" second_primes="<<second_count<<" hits="<<hits<<std::endl;
}
