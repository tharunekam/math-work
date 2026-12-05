#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using u64 = std::uint64_t;
using u128 = __uint128_t;

bool square(u128 v) {
    const auto approximate = std::sqrt(static_cast<long double>(v));
    u64 root = static_cast<u64>(approximate);
    while (u128(root)*root > v) --root;
    while (u128(root+1)*(root+1) <= v) ++root;
    return u128(root)*root == v;
}
struct Filter {
    unsigned modulus;
    std::vector<bool> allowed;
    Filter(unsigned m, u64 a, u64 b, u64 c) : modulus(m), allowed(m) {
        std::vector<bool> residues(m);
        for (unsigned r=0; r<m; ++r) residues[r*r%m] = true;
        for (unsigned r=0; r<m; ++r)
            allowed[r]=residues[((a%m*r+1)%m)*((b%m*r+1)%m)*((c%m*r+1)%m)%m];
    }
};
int main(int argc, char** argv) {
    if (argc != 2) return 2;
    u64 limit = std::stoull(argv[1]);
    u64 a,b,c;
    while (std::cin >> a >> b >> c) {
        if (!(0<a && a<b && b<c && a<=9 && b<=60 && c<=1000000000000ULL && limit<=1000000)) return 2;
        constexpr unsigned period=64*9*5*7;
        const std::array<unsigned,8> moduli={11,13,17,19,23,29,31,37};
        std::array<Filter,4> first={Filter(64,a,b,c),Filter(9,a,b,c),Filter(5,a,b,c),Filter(7,a,b,c)};
        std::vector<Filter> rest;
        for (unsigned m:moduli) rest.emplace_back(m,a,b,c);
        std::vector<unsigned> residues;
        for(unsigned r=0;r<period;++r) {
            bool ok=true;
            for(const auto& f:first) if(!f.allowed[r%f.modulus]) {ok=false; break;}
            if(ok) residues.push_back(r);
        }
        std::cout << a << ' ' << b << ' ' << c;
        for(u64 start=0;start<=limit;start+=period) {
            for(unsigned r:residues) {
                u64 x=start+r;
                if(x==0 || x>limit) continue;
                bool ok=true;
                for(const auto& f:rest) if(!f.allowed[x%f.modulus]) {ok=false; break;}
                if(ok && square(u128(a*x+1)*(b*x+1)*(c*x+1))) std::cout << ' ' << x;
            }
        }
        std::cout << '\n';
    }
}
