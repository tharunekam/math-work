#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>

// Compute the discriminant of one exact parity rectangle on a partition of
// its upper row indices. Every positive pair difference occurs in one shard.
int main(int argc, char** argv) {
    if (argc != 8) throw std::runtime_error("expected R-file, parity, smax, tmax, shard, shards, residue-file");
    std::ifstream input(argv[1]);
    mpz_class R;
    if (!(input >> R) || R <= 1) throw std::runtime_error("invalid joint residual");
    const int parity = std::stoi(argv[2]), smax = std::stoi(argv[3]), tmax = std::stoi(argv[4]);
    const int shard = std::stoi(argv[5]), shards = std::stoi(argv[6]);
    if (parity < 0 || parity > 1 || smax < 2 || tmax < 2 || shards < 1 || shard<0 || shard>=shards)
        throw std::runtime_error("invalid rectangle or shard");
    std::vector<mpz_class> fib(std::max(smax,tmax)+1);
    fib[1]=1;
    for (size_t i=2;i<fib.size();++i) fib[i]=fib[i-1]+fib[i-2];
    std::set<mpz_class> rows;
    for (int s=2;s<=smax;++s) for (int t=2;t<=tmax;++t) {
        const int a=mpz_odd_p(fib[s].get_mpz_t()), b=mpz_odd_p(fib[t].get_mpz_t());
        if ((!a && !b) || ((a+b)%2==parity)) continue;
        rows.insert(fib[s]+fib[t]*fib[t]);
    }
    std::vector<mpz_class> values(rows.begin(),rows.end()), buffer;
    buffer.reserve(4096);
    mpz_class accumulator=1, batch=1;
    std::uint64_t pairs=0;
    unsigned pending=0;
    auto flush=[&]() {
        if (pending) { buffer.push_back(batch); batch=1; pending=0; }
        while (buffer.size()>1) {
            size_t used=0;
            for (size_t i=0; i<buffer.size(); i+=2) {
                if (i+1<buffer.size()) mpz_mul(buffer[used].get_mpz_t(),buffer[i].get_mpz_t(),buffer[i+1].get_mpz_t());
                else if (used!=i) buffer[used]=std::move(buffer[i]);
                ++used;
            }
            buffer.resize(used);
        }
        if (!buffer.empty()) {
            accumulator*=buffer[0];
            mpz_mod(accumulator.get_mpz_t(),accumulator.get_mpz_t(),R.get_mpz_t());
            buffer.clear();
        }
    };
    for (size_t j=1;j<values.size();++j) if (int(j%shards)==shard) {
        for (size_t i=0;i<j;++i) {
            batch*=values[j]-values[i];
            ++pairs;
            if (++pending==32) {
                buffer.push_back(batch); batch=1; pending=0;
                if (buffer.size()==1024) flush();
            }
        }
    }
    flush();
    mpz_class gcd;
    mpz_gcd(gcd.get_mpz_t(),R.get_mpz_t(),accumulator.get_mpz_t());
    std::ofstream residue_file(argv[7],std::ios::binary);
    residue_file<<accumulator;
    if (!residue_file) throw std::runtime_error("could not write exact residue");
    std::cout<<"{\"parity\":"<<parity<<",\"smax\":"<<smax<<",\"tmax\":"<<tmax
             <<",\"shard\":"<<shard<<",\"shards\":"<<shards<<",\"rows\":"<<values.size()
             <<",\"pairs\":"<<pairs<<",\"joint_bits\":"<<mpz_sizeinbase(R.get_mpz_t(),2)
             <<",\"largest_shift\":\""<<values.back()<<"\",\"gcd\":\""<<gcd<<"\"}\n";
}
