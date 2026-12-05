// Read one row: H, the four positive marks, and an optional sparse slope supplement.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
using u64=std::uint64_t;
using u32=std::uint32_t;

u64 power(u64 x, u64 e, u64 p) {
    u64 y=1;
    for (; e; e/=2,x=x*x%p) if(e%2) y=y*x%p;
    return y;
}

std::vector<u32> primes(u64 limit) {
    std::vector<bool> composite(limit+1);
    std::vector<u32> out;
    for (u64 p=2;p<=limit;++p) {
        if(composite[p]) continue;
        out.push_back(p);
        if(p<=limit/p) for(u64 n=p*p;n<=limit;n+=p) composite[n]=true;
    }
    return out;
}

// For each a=1..H, choose the largest odd-valuation prime seen in each row.
void add_pivots(u64 x,u32 H,std::vector<u64>& pivot) {
    std::vector<u64> r(H+1);
    for(u64 a=1;a<=H;++a) r[a]=a*x+1;
    u64 limit=0;
    while((limit+1)*(limit+1)<=r[H]) ++limit;
    for(u64 p:primes(limit)) {
        if(x%p==0) continue;
        u64 first=p-power(x%p,p-2,p);
        for(u64 a=first;a<=H;a+=p) {
            bool odd=false;
            do {r[a]/=p; odd=!odd;} while(r[a]%p==0);
            if(odd && p>pivot[a]) pivot[a]=p;
        }
    }
    for(u32 a=1;a<=H;++a) if(r[a]>1 && r[a]>pivot[a]) pivot[a]=r[a];
}

struct Character {
    u64 p;
    std::array<unsigned char,64> nonsquare{};
    explicit Character(u64 prime):p(prime) {
        nonsquare.fill(1);
        for(u64 r=1;r<p;++r) nonsquare[r*r%p]=0;
    }
    unsigned int operator()(u64 n)const {
        u64 r=n%p;
        while(r==0) {n/=p;r=n%p;}
        return nonsquare[r];
    }
};
u64 hashkey(u64 x) {
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27;x*=0x94d049bb133111ebULL;
    return x^(x>>31);
}
struct Table {
    std::vector<u32> first,next;
    const std::vector<u64>& keys;
    explicit Table(const std::vector<u64>& k):next(k.size()),keys(k) {
        first.resize(std::bit_ceil(k.size()*2));
        for(u32 i=1;i<k.size();++i) {
            auto v=slot(k[i]);next[i]=first[v];first[v]=i;
        }
    }
    std::size_t slot(u64 x) const {
        auto v=hashkey(x)&(first.size()-1);
        while(first[v] && keys[first[v]]!=x) v=(v+1)&(first.size()-1);
        return v;
    }
};
