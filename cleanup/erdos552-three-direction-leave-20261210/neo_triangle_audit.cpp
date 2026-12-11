#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using i64 = std::int64_t;

// Exact independent prime-power screen. No floating point arithmetic.
int main(int argc, char** argv) {
    const int limit = argc > 1 ? std::stoi(argv[1]) : 10000000;
    assert(5 <= limit && limit <= 100000000);
    std::vector<int> spf(limit+2, 0);
    for (int p=2; p<=limit+1; ++p) {
        if (spf[p]) continue;
        spf[p]=p;
        if (i64(p)*p <= limit+1)
            for (i64 j=i64(p)*p; j<=limit+1; j+=p)
                if (!spf[j]) spf[j]=p;
    }
    auto factors = [&](int x) {
        std::vector<int> fs;
        while(x>1) {
            const int p=spf[x]; fs.push_back(p);
            do { x/=p; } while(x%p==0);
        }
        return fs;
    };
    auto powmod = [](i64 x, int e, int p) {
        i64 a=1; x%=p;
        while(e) { if(e&1) a=a*x%p; x=x*x%p; e>>=1; }
        return int(a);
    };
    auto order = [&](int x, int p) {
        int r=p-1;
        for(int l:factors(r))
            while(r%l==0 && powmod(x,r/l,p)==1) r/=l;
        assert(powmod(x,r,p)==1);
        return r;
    };
    i64 fields=0, congruence=0, order2=0, fullOrbit=0, sidon=0, cube=0, triangle=0;
    std::vector<int> surviving;
    for(int p=3; p<=limit; p+=2) if(spf[p]==p) {
        int r2=0;
        for(i64 q=p; q<=limit; q*=p) {
            if(q<5) continue;
            ++fields;
            if(q%8!=7) continue;
            ++congruence;
            if(!r2) r2=order(2,p);
            if(i64(r2)*(r2-1)>p-1) continue;
            ++order2;
            auto gs=factors(int(q+1));
            int r=1;
            for(int l:gs) r=std::lcm(r,order(l,p));
            if(i64(r)*(r-1)>p-1) continue;
            ++fullOrbit;
            std::vector<int> M{1}; std::set<int> seen{1};
            for(size_t j=0;j<M.size();++j)
                for(int l:gs) {
                    int z=i64(M[j])*l%p;
                    if(seen.insert(z).second) M.push_back(z);
                }
            assert(int(M.size())==r);
            // Distinct cosets of nonzero normalized differences.
            std::set<int> cosets;
            for(int u:M) if(u!=1) cosets.insert(powmod(u-1,r,p));
            if(int(cosets.size())!=r-1) continue;
            ++sidon;
            bool triple=false;
            for(int u:M) if(seen.count((2*p-1-u)%p)) { triple=true; break; }
            // A triple of multiplier scalars summing to zero can be divided by its third element.
            if(r%3==0) assert(triple);
            if(q==7 || r%3!=0) ++cube;
            if(q==7 || !triple) { ++triangle; surviving.push_back(int(q)); }
            std::cout << "sidon " << q << " p=" << p << " r=" << r
                      << " triple=" << triple << "\n";
        }
    }
    std::sort(surviving.begin(),surviving.end());
    std::cout << "limit=" << limit << " fields=" << fields << " congruence=" << congruence
              << " order2=" << order2 << " fullOrbit=" << fullOrbit << " sidon=" << sidon
              << " cube=" << cube << " triangle=" << triangle << "\nsurvivors:";
    for(int q:surviving) std::cout << ' ' << q;
    std::cout << '\n';
    // Exact positive control for q=7: logarithms in F_8 using primitive root x mod x^3+x+1.
    std::vector<int> pow2(7), log2(8,-1); int x=1;
    for(int i=0;i<7;++i){pow2[i]=x;log2[x]=i;x<<=1;if(x&8)x^=11;}
    assert(x==1);
    std::set<std::pair<int,int>> D, diff;
    for(int i=1;i<7;++i) D.insert({i,log2[1^pow2[i]]});
    assert(D.size()==6);
    for(auto [a,b]:D){
        assert(a!=0 && b!=0 && a!=b);
        assert(D.count({b,a}));
        assert(D.count({(b-a+7)%7,(7-a)%7}));
        assert(D.count({2*a%7,2*b%7}));
        for(auto [c,d]:D) if(a!=c || b!=d){
            int e=(a-c+7)%7,f=(b-d+7)%7;
            assert(e && f && e!=f && diff.insert({e,f}).second);
        }
    }
    assert(diff.size()==30);
    std::cout << "q=7 positive control: 30 distinct allowed differences, all 18 symmetry checks passed\n";
}
