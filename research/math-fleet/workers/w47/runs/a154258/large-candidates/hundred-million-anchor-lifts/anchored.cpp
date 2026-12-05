#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;
constexpr U low = 1200000000000000ULL, high = 1400000000000000ULL;
constexpr U wheel = 6469693230ULL;
constexpr unsigned sieve_limit = 12000;

U power(U a, U e, U m) {
    U result=1;
    while (e) {
        if (e&1) result=W(result)*a%m;
        a=W(a)*a%m;
        e>>=1;
    }
    return result;
}

// The seven fixed bases are deterministic over unsigned 64-bit inputs.
bool prime(U n) {
    if (n<2) return false;
    for (U p : {2,3,5,7,11,13,17,19,23,29,31,37}) if (n%p==0) return n==p;
    U d=n-1; unsigned s=0;
    while (!(d&1)) { d>>=1; ++s; }
    for (U a : {2,325,9375,28178,450775,9780504,1795265022}) {
        a%=n;
        if (!a) continue;
        U x=power(a,d,n);
        if (x==1 || x==n-1) continue;
        bool passes=false;
        for (unsigned j=1;j<s;++j) {
            x=W(x)*x%n;
            if (x==n-1) { passes=true; break; }
        }
        if (!passes) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc!=3) throw std::invalid_argument("usage: anchored residue output.csv");
    const U residue=std::stoull(argv[1]);
    if (residue>=wheel) throw std::invalid_argument("residue outside wheel");
    const U n0=low+(residue+wheel-low%wheel)%wheel;
    const U count=(high-n0)/wheel+1;
    std::vector<U> fib={0,1};
    while (fib.back()<high) fib.push_back(fib.back()+fib[fib.size()-2]);
    std::map<U,std::pair<unsigned,unsigned>> shifts;
    for (unsigned t=2;t<fib.size() && fib[t]<=(high-3)/fib[t];++t) {
        const U square=fib[t]*fib[t];
        for (unsigned s=2;s<fib.size() && fib[s]<=high-3-square;++s) {
            const U d=fib[s]+square;
            if ((d%2!=residue%2) && ((fib[s]|fib[t])&1))
                shifts.emplace(d,std::make_pair(s,t));
        }
    }
    std::vector<std::pair<U,U>> factors;
    for (U p=3;p<sieve_limit;p+=2)
        if (prime(p) && wheel%p) factors.emplace_back(p,power(wheel%p,p-2,p));
    std::vector<std::uint16_t> witnesses(count);
    std::vector<std::pair<unsigned,unsigned>> first(count);
    std::vector<unsigned char> possible(count);
    U primality_tests=0, sum=0;
    for (const auto& [d,idx]:shifts) {
        const U first_j=d+3<=n0?0:(d+3-n0+wheel-1)/wheel;
        if (first_j>=count) continue;
        auto add=[&](U j) {
            if (!witnesses[j]) first[j]=idx;
            ++witnesses[j]; ++sum;
        };
        // This gcd also handles a prime residual equal to a wheel factor.
        const U g=std::gcd((residue+wheel-d%wheel)%wheel,wheel);
        if (g>1) {
            if (prime(g) && d+g>=n0 && d+g<=high && (d+g-n0)%wheel==0)
                add((d+g-n0)/wheel);
            continue;
        }
        std::fill(possible.begin()+first_j,possible.end(),1);
        for (const auto& [p,inverse]:factors) {
            const U r=((d%p+p-n0%p)%p)*inverse%p;
            const U start=first_j+(r+p-first_j%p)%p;
            for (U j=start;j<count;j+=p) {
                if (n0+j*wheel!=d+p) possible[j]=0;
            }
        }
        for (U j=first_j;j<count;++j) if (possible[j]) {
            ++primality_tests;
            if (prime(n0+j*wheel-d)) add(j);
        }
    }
    const auto winner=std::min_element(witnesses.begin(),witnesses.end());
    std::map<unsigned,U> hist;
    std::ofstream out(argv[2]);
    out<<"n,distinct_primes,s,t\n";
    for (U j=0;j<count;++j) {
        ++hist[witnesses[j]];
        out<<n0+j*wheel<<','<<witnesses[j]<<','<<first[j].first<<','<<first[j].second<<'\n';
    }
    if (!out) throw std::runtime_error("failed writing certificate");
    std::cout<<"residue="<<residue<<" wheel="<<wheel<<" low="<<low<<" high="<<high
             <<" inputs="<<count<<" distinct_shifts="<<shifts.size()
             <<" primality_tests="<<primality_tests<<" sum="<<sum
             <<" minimum="<<*winner<<" first_minimum_n="<<n0+U(winner-witnesses.begin())*wheel<<"\n";
    for (const auto& [k,frequency]:hist) std::cout<<"hist "<<k<<' '<<frequency<<"\n";
}
