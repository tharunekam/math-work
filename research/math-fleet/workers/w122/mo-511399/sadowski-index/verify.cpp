// For each fixed Pell INDEX class, sieve all positive INPUTS by their residues.
// Usage: verify Xmax K t0 t1 < primes.txt > surviving-x-index-pairs.tsv
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using I=std::int64_t;
struct Prime {
    int p;
    std::vector<int> parameter, squares;
};
int main(int argc,char** argv) {
    if(argc!=5) return 2;
    int max_x=std::stoi(argv[1]),length=std::stoi(argv[2]);
    I t0=std::stoll(argv[3]),t1=std::stoll(argv[4]);
    std::vector<Prime> primes;
    int p;
    while(std::cin>>p) {
        bool is_prime=p>=2;
        for(int d=2;d*d<=p;++d) if(p%d==0) is_prime=false;
        assert(is_prime);
        std::vector<int> qr(p),seq{static_cast<int>(t0%p),static_cast<int>(t1%p)};
        for(int j=0;j<p;++j) qr[(I(j)*j)%p]=1;
        for(int k=2;k<=length+1;++k)
            seq.push_back(static_cast<int>((2114LL*seq[k-1]-seq[k-2]+1472LL+p)%p));
        assert(seq[length]==seq[0] && seq[length+1]==seq[1]);
        primes.push_back({p,seq,qr});
    }
    for(int k=0;k<length;++k) {
        std::vector<int> input(max_x);
        std::iota(input.begin(),input.end(),1);
        for(const auto& prime:primes) {
            I mod=prime.p, t=prime.parameter[k];
            I b=(12*t+7)%mod, c=(12*t*t+19*t+8)%mod;
            std::vector<int> admissible(mod);
            for(I r=0;r<mod;++r) {
                I product=(r+1)*((r*b+1)%mod)*((r*c+1)%mod)%mod;
                admissible[r]=prime.squares[product];
            }
            input.erase(std::remove_if(input.begin(),input.end(),[&](int x){
                return !admissible[x%prime.p];
            }),input.end());
            if(input.empty()) break;
        }
        for(int x:input) std::cout<<x<<'\t'<<k<<'\n';
    }
}
