#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

// Exact signed-sum deadline search. Build with g++ -O3 -std=c++17 -o signed_deadline_gmp signed_deadline_gmp.cpp -lgmpxx -lgmp.
using Ledger = std::array<mpz_class, 12>;
struct Fraction { int p, q; };

bool less(Fraction a, Fraction b) {
    return std::int64_t(a.p) * b.q < std::int64_t(b.p) * a.q;
}

class Search {
    int target;
    Fraction cutoff;
    std::vector<Ledger> ledgers;
    std::vector<int> row, best;
    std::vector<int> caps;
    mpz_class shifted;
    std::uint64_t nodes = 0, one_allowed = 0;

    void reset_caps() {
        for (int i = 1; i <= target; ++i) {
            auto cap = (std::int64_t(cutoff.p) * i * i * i - 1) / cutoff.q;
            if (cap > 1000000) throw std::invalid_argument("ceiling above supported million");
            caps[i] = static_cast<int>(cap);
        }
    }

    void insert(int k, int x, int origin) {
        const Ledger& old = ledgers[k];
        Ledger& next = ledgers[k+1];
        for (int p=0; p<=3; ++p) for (int q=0; q<=2; ++q) {
            int i = 3*p+q;
            mpz_mul_2exp(next[i].get_mpz_t(), old[i].get_mpz_t(), q*(x-origin));
            if (p>0) {
                mpz_mul_2exp(shifted.get_mpz_t(), next[i-3].get_mpz_t(), x);
                mpz_ior(next[i].get_mpz_t(), next[i].get_mpz_t(), shifted.get_mpz_t());
            }
            if (q>0) mpz_ior(next[i].get_mpz_t(), next[i].get_mpz_t(), next[i-1].get_mpz_t());
        }
    }

    void visit(int k, Fraction attained) {
        ++nodes;
        const int origin=row[k-1], rank=k+1;
        const int hi=caps[rank], cube=rank*rank*rank;
        const Ledger& ledger=ledgers[k];
        const int offset=2*origin;
        unsigned long pos=mpz_scan0(ledger[11].get_mpz_t(),offset+origin+1);
        for (;pos<=static_cast<unsigned long>(offset+hi);pos=mpz_scan0(ledger[11].get_mpz_t(),pos+1)) {
            ++one_allowed;
            const int x=static_cast<int>(pos)-offset;
            if (mpz_tstbit(ledger[10].get_mpz_t(), origin+2*x)) continue;
            Fraction term{x,cube};
            Fraction score=less(attained,term) ? term : attained;
            row[k]=x;
            if (rank==target) {
                if (less(score,cutoff)) { cutoff=score; best=row; reset_caps(); }
            } else {
                insert(k,x,origin);
                visit(k+1,score);
            }
        }
    }

public:
    Search(int n, Fraction cap): target(n),cutoff(cap),ledgers(n+1),row(n),caps(n+1) {
        reset_caps();
        ledgers[0][0]=1;
    }

    void run(const std::vector<int>& seed) {
        std::set<int> sums;
        Fraction attained{0,1};
        bool within=true;
        for (int i=0;i<static_cast<int>(seed.size());++i) {
            const int x=seed[i], origin=i ? seed[i-1]:0, rank=i+1;
            if (x<0 || x>1000000 || (i && x<=origin)) throw std::invalid_argument("invalid prefix");
            within=within && x<=caps[rank];
            for (int j=0;j<=i;++j) for (int k=0;k<=j;++k) {
                if (!sums.insert(x+seed[j]+seed[k]).second) throw std::invalid_argument("prefix not B3");
            }
            row[i]=x;
            Fraction term{x,rank*rank*rank};
            if (less(attained,term)) attained=term;
            insert(i,x,origin);
        }
        if (within) visit(static_cast<int>(seed.size()),attained);
        std::cout << "{\"nodes\":" << nodes << ",\"oneAllowed\":" << one_allowed
                  << ",\"price\":[" << cutoff.p << "," << cutoff.q << "],\"best\":";
        if (best.empty()) std::cout << "null";
        else {
            std::cout << "[";
            for (int i=0;i<target;++i) std::cout << (i ? "," : "") << best[i];
            std::cout << "]";
        }
        std::cout << "}\n";
    }
};

int main(int argc,char** argv) {
    try {
        if (argc<5) throw std::invalid_argument("expected length numerator denominator seed...");
        int n=std::stoi(argv[1]),p=std::stoi(argv[2]),q=std::stoi(argv[3]);
        if (n<2 || n>100 || p<1 || q<1 || argc-4>=n) throw std::invalid_argument("invalid parameters");
        std::vector<int> seed;
        for (int i=4;i<argc;++i) seed.push_back(std::stoi(argv[i]));
        Search search(n,{p,q});
        search.run(seed);
    } catch (const std::exception& err) {
        std::cerr << err.what() << '\n';
        return 2;
    }
}

