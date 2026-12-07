#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using UInt = std::uint64_t;
struct Shift { UInt value; unsigned i, j; };
struct Result { unsigned i, j; };

UInt power_mod(UInt a, UInt b, UInt p) {
    UInt result = 1;
    while (b) {
        if (b & 1) result = static_cast<UInt>((__uint128_t)result * a % p);
        b >>= 1;
        if (b) a = static_cast<UInt>((__uint128_t)a * a % p);
    }
    return result;
}

// These bases cover this program's explicit 4e12 upper bound.
// Independently replay the selected witnesses and the negative windows.
bool prime(UInt n) {
    for (unsigned q : {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}) {
        if (n % q == 0) return n == q;
    }
    if (n < 2) return false;
    UInt d = n - 1;
    unsigned e = 0;
    while (!(d & 1)) { d >>= 1; ++e; }
    for (UInt a : {2,3,5,7,11,13,17}) {
        UInt x = power_mod(a, d, n);
        if (x == 1 || x == n-1) continue;
        unsigned k = 1;
        for (; k < e; ++k) {
            x = static_cast<UInt>((__uint128_t)x * x % n);
            if (x == n-1) break;
        }
        if (k == e) return false;
    }
    return true;
}

std::vector<Shift> shifts(UInt cap) {
    std::vector<UInt> f{0,1};
    while (f.back() <= cap) f.push_back(f.back()+f[f.size()-2]);
    std::map<UInt,Shift> unique;
    for (unsigned i=2; f[i]<cap; ++i) {
        for (unsigned j=2; f[j]*f[j]<cap; ++j) {
            UInt v=f[i]+f[j]*f[j];
            if (v<=cap && ((f[i]|f[j])&1))
                unique.try_emplace(v,Shift{v,i,j});
        }
    }
    std::vector<Shift> out;
    for (const auto &entry : unique) out.push_back(entry.second);
    return out;
}

int main(int argc,char **argv) {
    if (argc!=4) return 2;
    unsigned lo=std::stoul(argv[1]), hi=std::stoul(argv[2]);
    if (lo<23 || lo>hi || hi>2000000) return 2;
    std::ofstream data(argv[3],std::ios::binary);
    if (!data) return 2;
    auto choices=shifts(UInt(hi)*hi);
    unsigned roots=0, outside=0, total=0;
    std::uint64_t trials=0;
    for (unsigned m=lo; m<=hi; ++m) {
        if (!prime(m)) continue;
        ++roots;
        auto center=UInt(m)*m;
        std::unordered_map<UInt,bool> memo;
        std::map<bool,std::vector<Shift>> parity;
        for (auto a : choices) parity[a.value%2].push_back(a);
        std::vector<Result> results;
        for (auto h : choices) {
            if (h.value>2*m) break;
            const auto &menu=parity[h.value%2];
            auto next=std::upper_bound(menu.begin(),menu.end(),h.value,
                [](UInt v,const Shift &a){return v<a.value;});
            // n-a is odd and strictly below m squared for all these alternatives.
            auto z=next;
            for (; z!=menu.end(); ++z) {
                UInt d=z->value-h.value;
                if (d>=center-2) break;
                auto [it,fresh]=memo.try_emplace(d,false);
                if (fresh) { it->second=prime(center-d); ++trials; }
                if (it->second) break;
            }
            if (z==menu.end() || z->value-h.value>=center-2) {
                std::cerr<<"unresolved m="<<m<<" offset="<<h.value<<"\n";
                return 3;
            }
            bool adj = z->value-h.value<2*m-1;
            if (!adj) ++outside;
            results.push_back({z->i,z->j});
        }
        for (auto r : results) { data.put(static_cast<char>(r.i));data.put(static_cast<char>(r.j)); }
        total+=results.size();
        if (roots%1000==0) std::cerr<<m<<" roots="<<roots<<" shifts="<<total<<" outside="<<outside<<"\n";
    }
    data.close();
    if (!data) return 4;
    std::cout<<"roots "<<roots<<" shifts "<<total<<" outside_adjacent "<<outside<<" primality_tests "<<trials<<"\n";
}
