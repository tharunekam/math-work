// Rank high-bit CRT targets by a second sieve, then count probable prime residuals on a shortlist.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <queue>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Entry = std::pair<int, unsigned long>;

static std::vector<int> primes_to(int limit) {
    std::vector<bool> composite(limit+1);
    std::vector<int> primes;
    for (int i=2; i<=limit; ++i) {
        if (composite[i]) continue;
        primes.push_back(i);
        for (long j=(long)i*i; j<=limit; j+=i) composite[j]=true;
    }
    return primes;
}

int main(int argc, char **argv) {
    if (argc != 7) throw std::runtime_error("usage: rank input first_k count sieve_bound shortlist report");
    std::ifstream in(argv[1]);
    mpz_class n0, modulus, upper;
    size_t size;
    in >> n0 >> modulus >> upper >> size;
    std::vector<mpz_class> shifts(size);
    for (auto &z:shifts) in >> z;
    if (!in) throw std::runtime_error("malformed input");
    const unsigned long first=std::stoul(argv[2]), count=std::stoul(argv[3]);
    const int bound=std::stoi(argv[4]), retain=std::stoi(argv[5]);
    if (count==0 || retain<=0 || n0+(first+count-1)*modulus>=upper) throw std::runtime_error("invalid scan interval");
    const unsigned long step=8192;
    std::vector<int> primes, inverses;
    for (int p:primes_to(bound)) {
        unsigned long residue=mpz_fdiv_ui(modulus.get_mpz_t(),p);
        if (!residue) continue;
        int inverse=1;
        while (inverse*residue%p!=1) ++inverse;
        primes.push_back(p);
        inverses.push_back(inverse);
    }
    std::vector<std::vector<int>> classes(size);
    std::vector<unsigned long> positive(size);
    for (size_t j=0; j<size; ++j) {
        mpz_class delta=shifts[j]-n0;
        classes[j].reserve(primes.size());
        for (size_t i=0;i<primes.size();++i)
            classes[j].push_back(mpz_fdiv_ui(delta.get_mpz_t(),primes[i])*inverses[i]%primes[i]);
        mpz_class threshold, needs=delta+3;
        mpz_cdiv_q(threshold.get_mpz_t(),needs.get_mpz_t(),modulus.get_mpz_t());
        positive[j]=threshold>0 ? threshold.get_ui() : 0;
    }
    std::priority_queue<Entry> picks;
    std::vector<uint8_t> good(step);
    std::vector<uint16_t> score(step);
    for (unsigned long start=first; start<first+count; start+=step) {
        const auto length=std::min(step,first+count-start);
        std::fill_n(score.begin(),length,0);
        for (size_t j=0;j<size;++j) {
            if (positive[j]>=start+length) continue;
            std::fill_n(good.begin(),length,1);
            for (size_t i=0;i<primes.size();++i) {
                unsigned p=primes[i];
                unsigned residue=(classes[j][i]+p-start%p)%p;
                for (unsigned x=residue; x<length; x+=p) good[x]=0;
            }
            auto begin=positive[j]>start ? positive[j]-start : 0;
            for (unsigned long x=begin;x<length;++x) score[x]+=good[x];
        }
        for (unsigned long i=0;i<length;++i) {
            Entry value={score[i],start+i};
            if ((int)picks.size()<retain) picks.push(value);
            else if (value<picks.top()) {picks.pop();picks.push(value);}
        }
    }
    std::vector<Entry> ordered;
    while (!picks.empty()) {ordered.push_back(picks.top());picks.pop();}
    std::reverse(ordered.begin(),ordered.end());
    std::ofstream output(argv[6]);
    output << "index\tsieve_survivors\tprobable_prime_shifts\tn\n";
    int minimum=(int)size+1;
    for (const auto &[score_value,k]:ordered) {
        mpz_class n=n0+k*modulus;
        int prime_count=0;
        for (const auto &z:shifts) {
            mpz_class delta=n-z;
            if (delta>=3 && mpz_probab_prime_p(delta.get_mpz_t(),12)>0) ++prime_count;
        }
        minimum=std::min(minimum,prime_count);
        output << k << '\t' << score_value << '\t' << prime_count << '\t' << n << '\n';
    }
    std::cout << "ranked " << count << " k at offset " << first << ", tested " << ordered.size()
              << ", minimum sieve survivors " << ordered.front().first
              << ", minimum probable prime shifts " << minimum << '\n';
}
