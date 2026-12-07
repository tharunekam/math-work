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
    bool pair_leaves;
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

    void record(Fraction score) {
        if (less(score,cutoff)) { cutoff=score; best=row; reset_caps(); }
    }

    // The seven mixed obstructions of SevenPairClassification. The first
    // four are exactly those involving one copy of the larger new site.
    void finish_pair(int k, Fraction attained) {
        const Ledger& ledger=ledgers[k];
        const int origin=row[k-1], rank=k+1, hi=caps[rank], cube=rank*rank*rank;
        const int final_cube=target*target*target, offset=2*origin;
        auto hit=[&](int p,int q,int value) {
            int index=value+q*origin;
            return index>=0 && mpz_tstbit(ledger[3*p+q].get_mpz_t(),index);
        };
        auto next=[&](int low) {
            return int(mpz_scan0(ledger[11].get_mpz_t(),offset+low))-offset;
        };
        for (int x=next(origin+1); x<=hi; x=next(x+1)) {
            ++one_allowed;
            if (hit(3,1,2*x)) continue;
            ++nodes;
            row[k]=x;
            Fraction term{x,cube};
            Fraction score=less(attained,term) ? term : attained;
            const int final_cap=caps[target];
            for (int y=next(x+1); y<=final_cap; y=next(y+1)) {
                if (hit(3,1,x+y) || hit(2,2,y-x) || hit(2,1,2*x-y) || hit(2,0,3*x-y)) continue;
                ++one_allowed;
                if (hit(3,1,2*y) || hit(2,1,2*y-x) || hit(1,1,2*(y-x)) || hit(1,0,3*x-2*y)) continue;
                row[k+1]=y;
                Fraction final_term{y,final_cube};
                record(less(score,final_term) ? final_term : score);
            }
        }
    }

    void visit(int k, Fraction attained) {
        ++nodes;
        if (pair_leaves && k+2==target) { finish_pair(k,attained); return; }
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
                record(score);
            } else {
                insert(k,x,origin);
                visit(k+1,score);
            }
        }
    }

public:
    Search(int n, Fraction cap,bool pairs): target(n),cutoff(cap),pair_leaves(pairs),ledgers(n+1),row(n),caps(n+1) {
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
        bool pairs=argc>1 && std::string(argv[1])=="--pair-leaves";
        if (pairs) { --argc; ++argv; }
        if (argc<5) throw std::invalid_argument("expected [--pair-leaves] length numerator denominator seed...");
        int n=std::stoi(argv[1]),p=std::stoi(argv[2]),q=std::stoi(argv[3]);
        if (n<2 || n>100 || p<1 || q<1 || argc-4>=n) throw std::invalid_argument("invalid parameters");
        std::vector<int> seed;
        for (int i=4;i<argc;++i) seed.push_back(std::stoi(argv[i]));
        Search search(n,{p,q},pairs);
        search.run(seed);
    } catch (const std::exception& err) {
        std::cerr << err.what() << '\n';
        return 2;
    }
}

