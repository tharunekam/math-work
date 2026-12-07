#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>

constexpr int degree = 43;
using Integer = std::int64_t;
using Signature = std::array<Integer, 11>;
constexpr std::array<int, 11> rough{1,11,13,17,19,23,29,31,37,41,43};
struct Row {Signature signature; unsigned signs;};
std::array<int,degree+1> parity{}, coefficient{};
std::array<Integer,degree+1> ghost{};
std::vector<Row> catalogue;

void enumerate(int n, int bits, unsigned signs) {
    if (n > degree) {
        Signature signature{};
        for (int i=0; i<11; ++i) signature[i]=ghost[rough[i]];
        catalogue.push_back({signature, signs});
        return;
    }
    Integer prior=0;
    for (int i=1; i<n; ++i) prior -= coefficient[i]*ghost[n-i];
    for (int value=-parity[n]; value<=parity[n]; value+=2) {
        coefficient[n]=value;
        ghost[n]=prior+n*value;
        enumerate(n+1, bits+parity[n], signs+(value<0 ? 1U<<bits : 0U));
    }
}

std::uint64_t mix(std::uint64_t x) {
    x^=x>>30; x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27; x*=0x94d049bb133111ebULL;
    return x^(x>>31);
}

bool same(const Signature& left, const Signature& right, unsigned mask) {
    for (int i=0; i<11; ++i) if ((mask>>i&1U) && left[i]!=right[i]) return false;
    return true;
}

// Hashing only finds possible matches. Equality is always tested on every selected integer.
std::pair<int,int> collision(unsigned mask) {
    std::unordered_multimap<std::uint64_t,unsigned> seen;
    for (unsigned j=0; j<catalogue.size(); ++j) {
        const Signature& x=catalogue[j].signature;
        std::uint64_t key=0;
        for (int i=0;i<11;++i) if (mask>>i&1U) key=(key^mix(x[i]))*0x9e3779b97f4a7c15ULL;
        auto [at,end]=seen.equal_range(key);
        for (; at!=end; ++at) if (same(x,catalogue[at->second].signature,mask)) {
            return {int(catalogue[at->second].signs),int(catalogue[j].signs)};
        }
        seen.emplace(key,j);
    }
    return {-1,-1};
}

int main(int argc, char** argv) {
    if(argc!=2) return 2;
    parity[0]=1;
    for(int w=1;w<=9;++w) for(int i=w;i<=degree;++i) parity[i]^=parity[i-w];
    catalogue.reserve(1U<<19); enumerate(1,0,0);
    if(catalogue.size()!=(1U<<19)) throw std::runtime_error("word count");
    std::ofstream pairs(argv[1]);
    if(!pairs) throw std::runtime_error("opening pair output");
    unsigned count=0;
    for(unsigned subset=0;subset<(1U<<11);++subset) if(__builtin_popcount(subset)==6) {
        auto [a,b]=collision(subset);
        if(a<0||a==b) throw std::runtime_error("no six-site collision");
        pairs<<subset<<'\t'<<a<<'\t'<<b<<'\n'; ++count;
    }
    // Ordered positions 4 ... 10 are the seven advertised primes.
    if(collision(0x7f0).first>=0) throw std::runtime_error("seven-site collision");
    std::cout<<"target_words "<<catalogue.size()<<" exact_seven_distinct "<<catalogue.size()
             <<" six_site_collision_pairs "<<count<<'\n';
}
