#include <algorithm>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <vector>

// Check every difference against the cofactor using a balanced product for each
// block of 128 earlier values. A zero difference also fails this test.
int main() {
    mpz_class cofactor;
    unsigned parity,n;
    if (!(std::cin>>cofactor>>parity>>n) || cofactor<1 || parity>1 || !n) return 2;
    std::vector<std::pair<unsigned,unsigned>> points(n);
    unsigned largest=0;
    for (auto& [s,t]:points) {
        if (!(std::cin>>s>>t) || s<2 || t<2 || s>10000 || t>10000) return 2;
        const unsigned odds=(s%3!=0)+(t%3!=0);
        if (!odds || odds%2==parity) return 2;
        largest=std::max({largest,s,t});
    }
    std::vector<mpz_class> fib(largest+1), values;
    fib[1]=1;
    for (unsigned i=2;i<=largest;++i) fib[i]=fib[i-1]+fib[i-2];
    mpz_class g;
    for (auto [s,t]:points) {
        mpz_class z=fib[s]+fib[t]*fib[t];
        for (size_t i=0;i<values.size();i+=128) {
            std::vector<mpz_class> block;
            for (size_t j=i;j<std::min(i+128,values.size());++j) block.push_back(z-values[j]);
            while(block.size()>1) {
                std::vector<mpz_class> next;
                for(size_t j=0;j<block.size();j+=2) {
                    if(j+1==block.size()) next.push_back(block[j]);
                    else next.emplace_back(block[j]*block[j+1]);
                }
                block=std::move(next);
            }
            mpz_gcd(g.get_mpz_t(),cofactor.get_mpz_t(),block[0].get_mpz_t());
            if(g!=1) { std::cerr<<"nonunit at "<<values.size()<<' '<<i<<'\n';return 1; }
        }
        values.push_back(z);
    }
    std::cout<<"points "<<n<<" unit_pairs "<<uint64_t(n)*(n-1)/2<<"\n";
}
