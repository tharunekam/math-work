// Enumerate exact primitive two-square solutions and retain every third-column hit.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <utility>
#include <vector>

using U64 = std::uint64_t;
using I128 = __int128_t;
using U128 = __uint128_t;
using Factors = std::map<int,int>;

struct Triple { int id; std::int64_t numerator; int denominatorRoot; };

Factors factors(int n) {
    Factors result;
    for (int p=2; p<=n/p; ++p) {
        while (n%p==0) { ++result[p]; n/=p; }
    }
    if (n>1) ++result[n];
    return result;
}

bool square(I128 z) {
    if (z<0) return false;
    U128 target=static_cast<U128>(z);
    U64 x=static_cast<U64>(std::sqrt(static_cast<long double>(target)));
    while (U128(x)*x>target) --x;
    while (U128(x+1)*(x+1)<=target) ++x;
    return U128(x)*x==target;
}

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    const int bound=std::stoi(argv[1]);
    if (bound<1 || bound>100000) return 3;
    std::map<int,std::vector<Triple>> groups;
    int gap;
    Triple t;
    while (std::cin>>gap>>t.id>>t.numerator>>t.denominatorRoot) {
        if (gap<1 || gap>30400 || t.denominatorRoot<1 || t.denominatorRoot>360) return 4;
        groups[gap].push_back(t);
    }
    std::vector<Factors> denominatorFactors(bound+1);
    for (int q=1;q<=bound;++q) denominatorFactors[q]=factors(q);
    for (const auto& [difference,triples]:groups) {
        const auto base=factors(difference);
        U64 primitive=0, tests=0, hits=0;
        for (int q=1;q<=bound;++q) {
            const U64 q2=U64(q)*q, shifted=U64(difference)*q2;
            if (shifted%4==2) continue;
            const bool halved=shifted%4==0;
            const U64 product=halved?shifted/4:shifted;
            auto f=base;
            for (auto [p,e]:denominatorFactors[q]) f[p]+=2*e;
            if (halved) f[2]-=2;
            std::vector<U64> divisors{1};
            for (auto [p,e]:f) {
                const auto end=divisors.size();
                U64 power=1;
                for (int k=1;k<=e;++k) {
                    power*=p;
                    if (q%p==0 && k<e) continue;
                    for (std::size_t i=0;i<end;++i) {
                        U64 d=divisors[i]*power;
                        if (d<=product/d) divisors.push_back(d);
                    }
                }
            }
            for (auto d:divisors) {
                const auto partner=product/d;
                const U64 n=halved ? partner-d : (partner-d)/2;
                if (std::gcd(n,U64(q))!=1) continue;
                ++primitive;
                for (const auto& test:triples) {
                    ++tests;
                    const I128 scaled=I128(n)*test.denominatorRoot;
                    if (!square(scaled*scaled+I128(test.numerator)*q2)) continue;
                    ++hits;
                    std::cout<<"hit "<<test.id<<' '<<n<<' '<<q<<'\n';
                }
            }
        }
        std::cout<<"gap "<<difference<<' '<<primitive<<' '<<tests<<' '<<hits<<'\n';
    }
}
