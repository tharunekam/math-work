#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using N = std::uint64_t;

void require(bool assertion) {
    if (!assertion) throw std::runtime_error("certificate verification failed");
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    unsigned low=std::stoul(argv[1]), high=std::stoul(argv[2]);
    require(low>=23 && low<=high && high<=2000000);
    std::ifstream data(argv[3],std::ios::binary);
    require(data.good());
    std::vector<bool> isprime(high+1,true);
    isprime[0]=isprime[1]=false;
    std::vector<unsigned> primes;
    for (unsigned d=2; d<=high; ++d) {
        if (!isprime[d]) continue;
        primes.push_back(d);
        for (N b=N(d)*d; b<=high; b+=d) isprime[b]=false;
    }
    const N max=N(high)*high+2*high;
    std::vector<N> fib{0,1};
    while (fib.back()<=max) fib.push_back(fib.back()+fib[fib.size()-2]);
    std::set<unsigned> shifts;
    for (unsigned j=2; fib[j]*fib[j]<=4*high; ++j) {
        for (unsigned i=2; fib[i]+fib[j]*fib[j]<=4*high; ++i) {
            if ((fib[i]%2)||(fib[j]%2)) shifts.insert(fib[i]+fib[j]*fib[j]);
        }
    }
    std::vector<unsigned> allowed(shifts.begin(),shifts.end());
    std::vector<unsigned char> composite(high);
    unsigned roots=0, outside=0, inputs=0, externalPrimeChecks=0;
    N minPrime=max,maxShift=0, negativeCandidates=0;
    for (auto m : primes) {
        if (m<low) continue;
        ++roots;
        const N square=N(m)*m, floor=N(m-1)*(m-1), first=floor+1;
        // The odd integers first, first+2, ..., m²-2 make up the whole open interval.
        std::fill_n(composite.begin(),m-1,0);
        for (auto q : primes) {
            if (q==2) continue;
            if (q>=m) break;
            N k=(first+q-1)/q;
            if (!(k%2)) ++k;
            for (N pos=(k*q-first)/2; pos<m-1; pos+=q) composite[pos]=1;
        }
        std::unordered_set<N> verifiedOutside;
        for (auto h : allowed) {
            if (h>2*m) break;
            ++inputs;
            int i=data.get(),j=data.get();
            require(i>=2 && j>=2 && unsigned(i)<fib.size() && unsigned(j)<fib.size());
            require((fib[i]%2)||(fib[j]%2));
            require(fib[j]<=high && fib[i]<=square+h);
            const N shift=fib[i]+fib[j]*fib[j];
            require(h<shift && shift+3<=square+h);
            const N p=square+h-shift;
            require(p%2==1 && p<square);
            minPrime=std::min(minPrime,p);
            maxShift=std::max(maxShift,shift);
            if (p>floor) {
                require(!composite[(p-first)/2]);
            } else {
                ++outside;
                if (verifiedOutside.insert(p).second) {
                    ++externalPrimeChecks;
                    for (auto q : primes) {
                        if (N(q)*q>p) break;
                        require(p%q!=0);
                    }
                }
                // Independently test all eligible shifts giving an odd residual inside the window.
                for (auto a=std::upper_bound(allowed.begin(),allowed.end(),h);
                     a!=allowed.end() && *a-h<2*m-1; ++a) {
                    const N alternative=square+h-*a;
                    if (!(alternative%2)) continue;
                    ++negativeCandidates;
                    require(composite[(alternative-first)/2]);
                }
            }
        }
        if (roots%1000==0) std::cerr<<m<<" roots="<<roots<<" inputs="<<inputs<<" outside="<<outside<<"\n";
    }
    require(data.get()==std::char_traits<char>::eof() && data.eof());
    std::cout<<"roots "<<roots<<" inputs "<<inputs<<" adjacent "<<inputs-outside
             <<" outside "<<outside<<" external_distinct_by_root "<<externalPrimeChecks
             <<" excluded_adjacent_candidates "<<negativeCandidates<<" smallest_prime "<<minPrime
             <<" largest_chosen_shift "<<maxShift<<"\n";
}
