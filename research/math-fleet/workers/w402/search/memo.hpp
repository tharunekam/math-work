// Exact isomorphism of a colored positive-edge graph. Hashes select candidates
// for a bijection check; a collision cannot close a branch.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <unordered_map>
#include <vector>

namespace memo {
using Graph=std::array<std::uint32_t,21>;
using Word=std::uint32_t;
constexpr Word b(int i){return Word(1)<<i;}
std::uint64_t mix(std::uint64_t x) {
    x ^= x>>30;x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x>>27;x *= 0x94d049bb133111ebULL;
    return x^(x>>31);
}
struct Entry{Graph g;Word low;};
std::unordered_multimap<std::uint64_t,Entry> items;
std::uint64_t hits;
std::uint64_t fingerprint(const Graph&g,int n,Word low) {
    std::array<uint64_t,21> col{}, next{};
    for(int i=0;i<n;++i)col[i]=mix(1+std::popcount(g[i])+24*((low>>i)&1));
    for(int k=0;k<4;++k) {
        for(int i=0;i<n;++i) {
            uint64_t sum=0;
            for(Word s=g[i];s;s&=s-1)sum+=col[std::countr_zero(s)];
            next[i]=mix(col[i]*7+sum*11+53+k);
        }
        col=next;
    }
    uint64_t sum=0;for(int i=0;i<n;++i)sum+=col[i];
    return mix(sum+n);
}
bool fill(const Graph&a,const Graph&g,Word left,Word free,Graph choices) {
    if(!left)return true;
    int v=-1,best=22;
    for(Word s=left;s;s&=s-1) {
        int u=std::countr_zero(s),cnt=std::popcount(choices[u]&free);
        if(cnt==0)return false;
        if(cnt<best){v=u;best=cnt;}
    }
    Word rest=left^b(v);
    for(Word s=choices[v]&free;s;s&=s-1) {
        int image=std::countr_zero(s);
        Graph next=choices;
        for(Word p=rest;p;p&=p-1){
            int u=std::countr_zero(p);
            next[u]&=(a[u]&b(v))?g[image]:~g[image];
        }
        if(fill(a,g,rest,free^b(image),next))return true;
    }
    return false;
}
bool iso(const Entry&e,const Graph&g,int n,Word low) {
    Graph choices{};Word all=b(n)-1;
    if(std::popcount(e.low)!=std::popcount(low))return false;
    for(int i=0;i<n;++i)for(int j=0;j<n;++j) {
        if(std::popcount(e.g[i])==std::popcount(g[j]) && ((e.low>>i)&1)==((low>>j)&1))choices[i]|=b(j);
    }
    return fill(e.g,g,all,all,choices);
}
bool seen(const Graph&g,int n,Word low){
    const auto k=fingerprint(g,n,low);
    const auto [a,z]=items.equal_range(k);
    for(auto it=a;it!=z;++it)if(iso(it->second,g,n,low)){++hits;return true;}
    items.emplace(k,Entry{g,low});
    return false;
}
}
