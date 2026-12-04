// Certify a representation for every target in an explicit 66-bit CRT progression.
#include <gmpxx.h>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

static bool proven_prime(const mpz_class &n) {
    // Sorenson–Webster: the first composite passing these 12 strong bases is
    // 318665857834031151167461, strictly above every input admitted below.
    static const std::array<unsigned long,12> bases={2,3,5,7,11,13,17,19,23,29,31,37};
    if (n<2) return false;
    for (auto p:bases) {
        if (n==p) return true;
        if (mpz_divisible_ui_p(n.get_mpz_t(),p)) return false;
    }
    if (!mpz_probab_prime_p(n.get_mpz_t(),0)) return false;
    const mpz_class minus=n-1;
    const auto s=mpz_scan1(minus.get_mpz_t(),0);
    const mpz_class d=minus>>s;
    mpz_class a,x;
    for (auto p:bases) {
        a=p;
        mpz_powm(x.get_mpz_t(),a.get_mpz_t(),d.get_mpz_t(),n.get_mpz_t());
        if (x==1 || x==minus) continue;
        bool pass=false;
        for (mp_bitcnt_t i=1;i<s;++i) {
            x=(x*x)%n;
            if (x==minus) {pass=true;break;}
        }
        if (!pass) return false;
    }
    return true;
}

int main(int argc,char** argv) {
    if (argc!=6) throw std::runtime_error("usage: exhaust input first_k count witness_indices.bin unresolved.txt");
    std::ifstream in(argv[1]);
    mpz_class n0,m,upper;
    size_t entries;
    in >> n0 >> m >> upper >> entries;
    std::vector<mpz_class> shifts(entries);
    for (auto &s:shifts) in >> s;
    if (!in || entries>65535 || upper>mpz_class("318665857834031151167461"))
        throw std::runtime_error("invalid deterministic-primality input");
    const unsigned long first=std::stoul(argv[2]), count=std::stoul(argv[3]);
    if (!count || n0+(first+count-1)*m>=upper) throw std::runtime_error("range outside interval");
    std::ofstream witnesses(argv[4],std::ios::binary), missing(argv[5]);
    mpz_class n=n0+first*m;
    unsigned long hits=0;
    for (unsigned long k=first;k<first+count;++k,n+=m) {
        unsigned index=65535;
        for (size_t i=0;i<entries;++i) {
            const mpz_class residual=n-shifts[i];
            if (residual>2 && proven_prime(residual)) {index=i;break;}
        }
        witnesses.put(static_cast<char>(index & 255));
        witnesses.put(static_cast<char>(index >> 8));
        if (index<65535) ++hits;
        else missing << k << ' ' << n << '\n';
    }
    if (!witnesses || !missing) throw std::runtime_error("writing receipt failed");
    std::cout << "exact prime witnesses " << hits << " of " << count << ", unresolved " << count-hits << '\n';
}
