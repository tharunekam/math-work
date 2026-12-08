#pragma once
// Exact arithmetic and conservative prime sieves for rational square-sum graphs.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
using i128 = __int128_t;
using u128 = __uint128_t;
using u64 = std::uint64_t;

struct Label { i128 top; int q; };

std::string decimal(i128 x) {
    bool neg = x < 0;
    if (neg) x = -x;
    std::string out;
    do { out.push_back(char('0' + x%10)); x/=10; } while (x);
    if (neg) out.push_back('-');
    std::reverse(out.begin(), out.end());
    return out;
}

bool square(i128 n) {
    if (n < 0) return false;
    u128 m = n;
    u64 x = static_cast<u64>(std::sqrt(static_cast<long double>(m)));
    while (u128(x)*x > m) --x;
    while (u128(x+1)*(x+1) <= m) ++x;
    return u128(x)*x == m;
}

std::map<u64,int> factor(u64 v) {
    std::map<u64,int> f;
    for (u64 p=2; p*p<=v; p+=p==2?1:2) {
        while (!(v%p)) { ++f[p]; v/=p; }
    }
    if (v>1) ++f[v];
    return f;
}

std::vector<Label> vertices(u64 A, u64 B, i128 exclude1, i128 exclude2, int bound) {
    const u64 d=B-A;
    const auto df=factor(d);
    std::vector<Label> result;
    for (int q=1; q<=bound; ++q) {
        const u64 qq=u64(q)*q, diff=d*qq;
        auto ff=df;
        for (auto [p,e]:factor(q)) ff[p]+=2*e;
        std::vector<u64> divisors={1};
        for (auto [p,e]:ff) {
            const std::size_t old=divisors.size();
            u64 pe=1;
            for (int k=1;k<=e;++k) {
                pe*=p;
                for (std::size_t j=0;j<old;++j) divisors.push_back(divisors[j]*pe);
            }
        }
        for (u64 l:divisors) {
            u64 h=diff/l;
            if(l>h || (l^h)&1) continue;
            u64 a=(h-l)/2;
            if (std::gcd(a,(u64)q)!=1) continue;
            i128 t=i128(a)*a-i128(A)*qq;
            if (q==1 && (t==exclude1||t==exclude2)) continue;
            result.push_back({t,q});
        }
    }
    return result;
}

struct PrimeFilter {
    int p, words;
    std::vector<int> residues;
    std::vector<u64> bits;
    std::vector<char> isqr;
    PrimeFilter(int p_, const std::vector<Label>& labels)
        : p(p_), words((labels.size()+63)/64),
          bits((p+1)*words,0), isqr(p,0) {
        std::vector<int> inv(p,0); inv[1]=1;
        for (int j=2;j<p;++j) inv[j]=p-(p/j)*inv[p%j]%p;
        for (int j=0;j<p;++j) isqr[j*j%p]=1;
        for (auto a:labels) {
            int t=int(a.top%p); if(t<0)t+=p;
            const int qm = a.q % p;
            residues.push_back(qm == 0 ? p : (t*inv[qm]%p)*inv[qm]%p);
        }
        std::vector<std::vector<int>> compatible(p+1);
        for(int a=0;a<p;++a)for(int b=0;b<p;++b)if(isqr[(a+b)%p])compatible[b].push_back(a);
        for(int a=0;a<p;++a)compatible[p].push_back(a);
        for (std::size_t i=0;i<labels.size();++i) {
            const u64 bit=1ULL<<(i%64);
            bits[p*words+i/64]|=bit;
            for (int b:compatible[residues[i]]) bits[b*words+i/64]|=bit;
        }
    }
};

