#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_set>
#include <utility>
#include <vector>

using Integer = __int128_t;
using Residue = std::uint64_t;
using Gaussian = std::pair<Integer, Integer>;
using Factor = std::pair<Gaussian, int>;

Gaussian multiply(Gaussian a, Gaussian b) {
    return {a.first*b.first-a.second*b.second, a.first*b.second+a.second*b.first};
}

Gaussian power(Gaussian z, int exponent) {
    Gaussian result{1,0};
    for (int i=0; i<exponent; ++i) result=multiply(result,z);
    return result;
}

void verify(const std::vector<Factor>& factors) {
    Integer H=1;
    std::size_t expected=1;
    std::vector<Gaussian> points{{1,1}};
    for (const auto& [z,e]: factors) {
        const Gaussian conjugate{z.first,-z.second};
        const Integer p=z.first*z.first+z.second*z.second;
        for (int i=0; i<e; ++i) H*=p;
        expected*=2*e+1;
        std::vector<Gaussian> next;
        for (int k=0; k<=2*e; ++k) {
            const auto factor=multiply(power(z,k),power(conjugate,2*e-k));
            for (auto point: points) next.push_back(multiply(point,factor));
        }
        points.swap(next);
    }
    std::set<Integer> exact;
    for (auto [u,v]: points) {
        assert(u*u+v*v==2*H*H);
        const Integer d=u*u-H*H;
        if (d!=0) exact.insert(d>0 ? d : -d);
    }
    assert(exact.size()==(expected-1)/2);
    constexpr Residue modulus=(Residue{1}<<61)-1;
    constexpr Residue mask=(Residue{1}<<20)-1;
    std::vector<unsigned char> present(mask+1,0);
    std::unordered_set<Residue> lookup;
    std::vector<Integer> offsets(exact.begin(),exact.end());
    std::vector<Residue> residues;
    for (Integer d: offsets) {
        Residue r=static_cast<Residue>(d%modulus);
        residues.push_back(r);
        present[r&mask]=1;
        lookup.insert(r);
    }
    std::uint64_t modular_hits=0,exact_hits=0;
    for (std::size_t i=0; i<offsets.size(); ++i) {
        for (std::size_t j=0; j<=i; ++j) {
            Residue z=residues[i]+residues[j];
            if (z>=modulus) z-=modulus;
            if (present[z&mask] && lookup.count(z)) {
                ++modular_hits;
                if (exact.count(offsets[i]+offsets[j])) ++exact_hits;
            }
        }
    }
    const std::uint64_t pairs=offsets.size()*(offsets.size()+1)/2;
    std::cout<<static_cast<Residue>(H)<<' '<<offsets.size()<<' '<<pairs<<' '
             <<modular_hits<<' '<<exact_hits<<'\n';
}

int main() {
    verify({{{2,1},17},{{3,2},1}});
    verify({{{2,1},4},{{3,2},3},{{4,1},3},{{5,2},2}});
    verify({{{2,1},2},{{3,2},2},{{4,1},2},{{5,2},2},{{6,1},2}});
    verify({{{2,1},1},{{3,2},1},{{4,1},1},{{5,2},1},{{6,1},1},
            {{5,4},1},{{7,2},1},{{6,5},1},{{8,3},1},{{8,5},1}});
}
