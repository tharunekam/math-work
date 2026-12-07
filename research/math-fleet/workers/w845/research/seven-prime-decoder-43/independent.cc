#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
constexpr int N=43;
using Z=std::int64_t;
using Primes=std::array<Z,7>;
int main() {
    // Compute the mod-2 parity of 1 / product(1-x^i) by polynomial division.
    std::uint64_t denominator=1;
    for(int i=1;i<=9;++i) denominator^=denominator<<i;
    std::array<int,N+1> odd{}; odd[0]=1;
    std::vector<int> support;
    for(int j=1;j<=N;++j) {
        for(int k=1;k<=j;++k) if(denominator>>k&1ULL) odd[j]^=odd[j-k];
        if(odd[j]) support.push_back(j);
    }
    if(support.size()!=19) throw std::runtime_error("parity");
    constexpr int prime[7]={19,23,29,31,37,41,43};
    std::vector<Primes> projections;
    for(unsigned signs=0;signs<(1U<<19);++signs) {
        std::array<int,N+1> a{}; a[0]=1;
        for(unsigned bit=0;bit<support.size();++bit) a[support[bit]]=(signs>>bit&1U)?-1:1;
        // First form the inverse as a separate formal series. Then sample x A' times it.
        std::array<Z,N+1> inverse{}; inverse[0]=1;
        for(int n=1;n<=N;++n) for(int k:support) {
            if(k>n) break;
            inverse[n]-=a[k]*inverse[n-k];
        }
        Primes key{};
        for(int i=0;i<7;++i) for(int k:support) {
            if(k>prime[i]) break;
            key[i]+=k*a[k]*inverse[prime[i]-k];
        }
        projections.push_back(key);
    }
    std::sort(projections.begin(),projections.end());
    if(std::adjacent_find(projections.begin(),projections.end())!=projections.end())
        throw std::runtime_error("duplicate seven-coordinate tuple");
    std::cout<<"independent_sorted_exact_tuples "<<projections.size()<<'\n';
}
