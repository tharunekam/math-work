#include <gmpxx.h>
#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using ulong = unsigned long;
using Z = mpz_class;
static_assert(sizeof(ulong) == 8);

struct Filter {
    unsigned modulus;
    std::vector<bool> admissible;
    Filter(unsigned m, const Z& b, const Z& c) : modulus(m), admissible(m) {
        const ulong bm=mpz_fdiv_ui(b.get_mpz_t(),m), cm=mpz_fdiv_ui(c.get_mpz_t(),m);
        std::vector<bool> square(m);
        for(ulong u=0; u<m; ++u) square[u*u%m]=true;
        for(ulong x=0; x<m; ++x)
            admissible[x]=square[((x+1)*((bm*x+1)%m)%m)*((cm*x+1)%m)%m];
    }
};

static ulong square_root(ulong n) {
    ulong x=static_cast<ulong>(std::sqrt(static_cast<long double>(n)));
    while(x>0 && x>n/x) --x;
    while(x+1<=n/(x+1)) ++x;
    return x;
}

int main() {
    std::string family;
    ulong index, ceiling, nknown, nkernels;
    Z b,c;
    while(std::cin>>family>>index>>b>>c>>ceiling>>nknown) {
        if(ceiling>=(1UL<<63)) throw std::runtime_error("sieve bound exceeds native range");
        std::set<Z> xs,inside;
        for(ulong i=0;i<nknown;++i) {Z x;std::cin>>x;xs.insert(x);}
        std::cin>>nkernels;
        std::vector<Filter> filters;
        for(unsigned m: {4032,715,323,667,1147,1763})
            filters.emplace_back(m,b,c);
        ulong tested=0,passed=0;
        for(ulong i=0;i<nkernels;++i) {
            ulong d;
            std::cin>>d;
            if(!d || d>ceiling+1)throw std::runtime_error("invalid d");
            const ulong last=square_root((ceiling+1)/d);
            for(ulong u=1;u<=last;++u) {
                ulong x=d*u*u-1;
                if(!x)continue;
                ++tested;
                bool possible=true;
                for(auto&f:filters)if(!f.admissible[x%f.modulus]){possible=false;break;}
                if(!possible)continue;
                ++passed;
                Z v=(Z(x)+1)*(b*x+1)*(c*x+1);
                if(mpz_perfect_square_p(v.get_mpz_t()))inside.insert(Z(x));
            }
        }
        for(const Z& x:xs)if(x<=ceiling && !inside.contains(x))throw std::runtime_error("sieve missed known x");
        xs.insert(inside.begin(),inside.end());
        std::cout<<family<<" "<<index<<" "<<ceiling<<" "<<tested<<" "<<passed<<" "<<xs.size();
        for(const Z& x:xs)std::cout<<" "<<x;
        std::cout<<"\n";
    }
}
