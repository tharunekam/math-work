#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;

void require(bool ok) {
    if (!ok) throw std::runtime_error("escape certificate is invalid");
}

unsigned divisor(U p,const std::vector<unsigned> &primes) {
    for (auto q : primes) {
        if (U(q)*q>p) break;
        if (p%q==0) return q;
    }
    return 0;
}

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    const unsigned low=1732051, high=2000000;
    // Include divisors up to and including the largest possible square root of an above-center prime.
    std::vector<bool> sieve(high+2,true);
    std::vector<unsigned> primes;
    for (unsigned i=2; i<=high+1; ++i) if (sieve[i]) {
        primes.push_back(i);
        for (U v=U(i)*i; v<=high+1; v+=i) sieve[v]=false;
    }
    std::vector<U> f{0,1};
    while (f.back()<U(high+1)*(high+1)) f.push_back(f.back()+f[f.size()-2]);
    auto offsets=[&](U limit) {
        std::set<U> values;
        for (unsigned i=2; f[i]<limit; ++i) {
            for (unsigned j=2; f[j]*f[j]<limit; ++j) {
                U a=f[i]+f[j]*f[j];
                if (a<=limit && (f[i]%2 || f[j]%2)) values.insert(a);
            }
        }
        return values;
    };
    auto shifts=offsets(2*high);
    std::ifstream witness(argv[1],std::ios::binary),escape(argv[2],std::ios::binary);
    require(witness.good() && escape.good());
    unsigned points=0,good=0,forced=0,larger=0, previousWindow=0;
    U largest=0, ratioNum=0, ratioDen=1,whole=0;
    for (auto m : primes) if (m>=low && m<=high) {
        U center=U(m)*m, width=2*m-1;
        for (auto h : shifts) {
            if (h>2*m) break;
            ++points;
            int s=witness.get(), t=witness.get();
            require(s>=2 && t>=2 && unsigned(s)<f.size() && unsigned(t)<f.size());
            U displacement=f[s]+f[t]*f[t]-h;
            if (displacement<width) { ++previousWindow;continue; }
            int i=escape.get(), j=escape.get();
            require(i>=0 && j>=0);
            if (i || j) {
                require(i>=2 && j>=2 && unsigned(i)<f.size() && unsigned(j)<f.size());
                U a=f[i]+f[j]*f[j];
                require(a<h && (f[i]%2 || f[j]%2));
                U p=center+h-a;
                require(p%2 && p>center && p<U(m+1)*(m+1) && !divisor(p,primes));
                ++good;
                continue;
            }
            // No larger eligible prime than the archived witness exists in this exceptional case.
            U best=center-displacement;
            require(best>2 && best%2 && !divisor(best,primes));
            unsigned count=0;
            for (U a : offsets(h+displacement-1)) {
                U p=center+h-a;
                if (p%2) { require(divisor(p,primes)>1); ++count; }
            }
            require(U(m-2)*(m-2)<best && best<U(m-1)*(m-1));
            ++forced;larger+=count;
            largest=std::max(largest,displacement);
            if (displacement*ratioDen>ratioNum*width) { ratioNum=displacement;ratioDen=width; }
            ++whole;
            std::cout<<"forced "<<m<<' '<<h<<' '<<best<<' '<<displacement<<' '<<count<<'\n';
        }
    }
    require(witness.get()==EOF && witness.eof() && escape.get()==EOF && escape.eof());
    std::cout<<"points "<<points<<" preceding "<<previousWindow<<" above "<<good<<" forced "<<forced
             <<" larger_factored "<<larger<<" max_retreat "<<largest<<" max_ratio "<<ratioNum<<'/'<<ratioDen
             <<" exactly_one_whole_interval "<<whole<<'\n';
}
