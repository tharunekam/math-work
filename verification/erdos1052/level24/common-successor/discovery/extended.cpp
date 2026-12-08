#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;

// Montgomery reduction, for q < 2^42 and a,b<q. The sum fits 128 bits.
static U mul(U a, U b, U q, U inverse) {
    Wide t = Wide(a)*b;
    U m = U(t)*inverse;
    U u = U((t+Wide(m)*q)>>64);
    return u < q ? u : u-q;
}

static U seed(U q) {
    U inverse=q;
    for (int i=0;i<5;++i) inverse *= 2-q*inverse;
    inverse=0-inverse;
    U x=(Wide(53)<<64)%q;
    for (int i=0;i<24;++i) x=mul(x,x,q,inverse);
    return mul(x,1,q,inverse);
}

int main(int argc, char** argv) {
    if(argc!=3) return 1;
    const U first=std::stoull(argv[1]), last=std::stoull(argv[2]);
    if(first<7 || last<first || last >= (U(1)<<42)) throw std::runtime_error("invalid range");
    U limit=std::sqrt(double(last));
    while((limit+1)*(limit+1)<=last) ++limit;
    while(limit*limit>last) --limit;
    std::vector<bool> composite(limit+1);
    std::vector<U> primes;
    for(U p=5;p<=limit;p+=2){
        if(p%3==0 || composite[p]) continue;
        primes.push_back(p);
        if(p*p<=limit) for(U i=p*p;i<=limit;i+=p) composite[i]=true;
    }
    const U first_k=(first+4)/6, last_k=(last-1)/6;
    U prime_count=0,hits=0;
    for(U begin=first_k;begin<=last_k;){
        U end=std::min(begin+U(1<<20),last_k+1);
        std::vector<bool> blocked(end-begin);
        for(U p:primes){
            // choose t=1 or 5 such that pt=1 mod 6, so pt=6k+1.
            U residue=(p*(p%6)-1)/6;
            U start=begin+(residue+p-begin%p)%p;
            for(U k=start;k<end;k+=p) if(6*k+1!=p) blocked[k-begin]=true;
        }
        for(U k=begin;k<end;++k){
            if(blocked[k-begin]) continue;
            U q=6*k+1;
            ++prime_count;
            if(seed(q) == q-3){
                ++hits;
                std::cout << "factor " << q << '\n' << std::flush;
            }
        }
        begin=end;
    }
    std::cout << "bounds " << first << ' ' << last << "\nprimes_1_mod_6 " << prime_count << "\nhits " << hits << '\n';
}
