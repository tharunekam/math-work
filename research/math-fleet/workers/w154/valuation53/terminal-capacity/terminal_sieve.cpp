#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

// A prime of the form 2^u 53^w-1 passes every proper-divisor and Fermat test.
// Counting all survivors gives a rigorous upper bound even in the presence of pseudoprimes.
int main(int argc, char **argv) {
    if (argc != 3 && argc != 4) return 2;
    const bool pairs=argc==4 && std::string(argv[3])=="--pairs";
    if(argc==4 && !pairs)return 2;
    const int bits = std::stoi(argv[1]), trial = std::stoi(argv[2]);
    if (bits < 6 || bits > 8192 || trial < 3 || trial > 100000) return 2;
    int limit = std::max(bits, trial);
    std::vector<bool> prime(limit+1, true);
    prime[0] = prime[1] = false;
    for (int p=2; p<=limit/p; ++p) if (prime[p])
        for (int k=p*p; k<=limit; k+=p) prime[k]=false;
    mpz_class top = mpz_class(1) << bits;
    std::vector<mpz_class> powers{1};
    while (powers.back()*53 <= top) powers.push_back(powers.back()*53);
    const int maxlog = int(powers.size())-1;
    unsigned long long total=0, survivors=0, pretested=0;
    for (int w=0;w<=maxlog;++w) {
        mpz_class quot=top/powers[w];
        const int umax=mpz_sizeinbase(quot.get_mpz_t(),2)-1;
        std::vector<bool> good(umax+1,true);
        if(umax<1) continue;
        for(int p=3;p<=trial;p+=2) if(prime[p] && p!=53) {
            unsigned a=mpz_fdiv_ui(powers[w].get_mpz_t(),p);
            for(int u=1;u<=umax;++u) {
                a=(a+a)%p;
                if(a==1 && !(u<18 && powers[w] <= p && ((powers[w]<<u)-1 == p))) good[u]=false;
            }
        }
        unsigned long long count=0, weight=0;
        mpz_class candidate, exp, residue;
        for(int u=1;u<=umax;++u) {
            if(!good[u] || (w>0 && std::gcd(u,w)>1) || (w==0 && !prime[u]))continue;
            candidate=(powers[w]<<u)-1;
            if(candidate<=2 || candidate==53)continue;
            ++pretested;
            exp=candidate-1;
            mpz_set_ui(residue.get_mpz_t(),2);
            mpz_powm(residue.get_mpz_t(),residue.get_mpz_t(),exp.get_mpz_t(),candidate.get_mpz_t());
            if(residue!=1)continue;
            // floor(log_53(candidate+1)) using strictly increasing integer powers.
            int lev=int(std::upper_bound(powers.begin(),powers.end(),candidate+1)-powers.begin())-1;
            ++count;weight+=maxlog-lev+w;
            if(pairs) std::cout << u << " " << w << "\n";
        }
        total+=weight;survivors+=count;
    }
    std::cout << "{\"bits\":"<<bits<<",\"trial\":"<<trial<<",\"max_log53\":"<<maxlog
        <<",\"fermat_tests\":"<<pretested<<",\"terminal_candidates\":"<<survivors
        <<",\"ordinary_capacity\":"<<total<<",\"full_capacity\":"<<total+1+maxlog<<"}\n";
}
