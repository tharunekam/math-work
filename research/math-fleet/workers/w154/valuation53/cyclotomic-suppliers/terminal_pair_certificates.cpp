// Exhaust prime powers in a bounded range. Each retained record is a proper
// divisor or a Fermat witness for one of the three necessary primes.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using word = std::uint64_t;
word power_mod(word a, word e, word n) {
    word r = 1;
    while (e) {
        if (e & 1) r = static_cast<word>(static_cast<unsigned __int128>(r)*a % n);
        a = static_cast<word>(static_cast<unsigned __int128>(a)*a % n);
        e /= 2;
    }
    return r;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int cap = std::atoi(argv[1]);
    if (cap < 11 || cap > 100000) return 2;
    const int limit = std::max(100000, 2*cap+1);
    std::vector<int> factor(limit+1);
    std::vector<int> primes;
    for (int p=2; p<=limit; ++p) {
        if (factor[p]) continue;
        primes.push_back(p);
        for (int k=p; k<=limit; k+=p) if (!factor[k]) factor[k]=p;
    }
    std::vector<int> bases(cap+1);
    for (int q : primes) {
        if (q < 11 || q > cap) continue;
        for (word s=q; s<=static_cast<word>(cap); s*=q) bases[s]=q;
    }
    for (int s=11; s<=cap; ++s) {
        if (!bases[s]) continue;
        const int u = 2*s+1;
        const char* type = "u";
        word w = factor[u];
        if (w==static_cast<word>(u)) {
            w=0;
            type="parent";
            for (int l : primes) {
                // The smallest parent is 4^12-3 > 100000.
                if (l>100000) break;
                if (l>3 && power_mod(4,s+1,l)==3) { w=l; break; }
            }
            if (!w) {
                type="terminal";
                for (int i=1; i<=20000; ++i) {
                    word l=2ULL*i*u+1;
                    if ((l%8==1 || l%8==7) && power_mod(2,u,l)==1 &&
                        (u>=32 || l<((word(1)<<u)-1))) { w=l; break; }
                }
            }
            if (!w) {
                mpz_class n=(mpz_class(1)<<u)-1, a=3, exp=n-1, r;
                mpz_powm(r.get_mpz_t(),a.get_mpz_t(),exp.get_mpz_t(),n.get_mpz_t());
                if (r!=1) { type="fermat-terminal"; w=3; }
                else {
                    n=2*n-1; exp=n-1;
                    mpz_powm(r.get_mpz_t(),a.get_mpz_t(),exp.get_mpz_t(),n.get_mpz_t());
                    if (r!=1) { type="fermat-parent"; w=3; }
                }
            }
        }
        if (!w) {std::cerr<<"unresolved "<<s<<"\n";return 1;}
        std::cout<<s<<" "<<type<<" "<<w<<"\n"<<std::flush;
    }
}
