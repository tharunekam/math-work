// Positive two-factor square inputs for primitive pairs of square coefficients.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
using U = std::uint64_t;
using W = __uint128_t;
using Factors = std::vector<std::pair<U, int>>;

void factor(unsigned n, const std::vector<unsigned>& smallest, Factors& out) {
    while (n > 1) {
        unsigned p = smallest[n];
        int e = 0;
        do { n /= p; e += 2; } while (n % p == 0);
        auto it = std::find_if(out.begin(),out.end(),[p](auto item){return item.first==p;});
        if (it == out.end()) out.emplace_back(p,e);
        else it->second += e;
    }
}

struct Enumeration {
    U p, q, P, Q, cutoff, residue, modulus;
    Factors factors;
    std::vector<U> hits;

    void visit(std::size_t i, U k) {
        if (i != factors.size()) {
            auto [prime, exp] = factors[i];
            for (int j=0; ; ++j) {
                visit(i+1,k);
                if (j == exp || k > (cutoff-1)/prime) break;
                k *= prime;
            }
            return;
        }
        if (k % modulus != residue) return;
        W d=Q-P, b=d*d/k;
        if ((b-k)%(4*p*q)) return;
        W nx=b+k-2*(P+Q), dx=4*W(P)*Q;
        if (nx % dx) return;
        W x=nx/dx;
        if (!x || x>UINT64_MAX) std::abort();
        hits.push_back(static_cast<U>(x));
    }

    Enumeration(U p_,U q_,const std::vector<unsigned>& sieve):
        p(p_),q(q_),P(p*p),Q(q*q),cutoff((q-p)*(q-p)),
        residue((P+Q)%(2*p*q)),modulus(2*p*q) {
        if (cutoff<=1) return;
        factor(q-p,sieve,factors);
        factor(q+p,sieve,factors);
        visit(0,1);
        std::sort(hits.begin(),hits.end());
    }
};

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    unsigned pmax=std::stoul(argv[1]),qmax=std::stoul(argv[2]);
    if (qmax>5000000 || pmax>qmax || pmax==0) return 2;
    std::vector<unsigned> sieve(qmax+pmax+1);
    for (unsigned i=2;i<sieve.size();++i) {
        if (sieve[i]) continue;
        for(U j=i;j<sieve.size();j+=i) if(!sieve[j]) sieve[j]=i;
    }
    std::vector<U> hist(1,0);
    for(unsigned p=1;p<=pmax;++p) for(unsigned q=p+1;q<=qmax;++q) {
        if(std::gcd(p,q)!=1) continue;
        Enumeration scan(p,q,sieve);
        auto &xs=scan.hits;
        if(xs.size()>=hist.size()) hist.resize(xs.size()+1,0);
        ++hist[xs.size()];
        if(xs.size()<2) continue;
        std::cout<<p<<' '<<q;
        for(U x:xs) std::cout<<' '<<x;
        std::cout<<'\n';
    }
    for(std::size_t i=0;i<hist.size();++i) std::cerr<<i<<' '<<hist[i]<<'\n';
}
