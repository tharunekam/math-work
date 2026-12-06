#include <algorithm>
#include <array>
#include <map>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>

// List every nonunit gcd of an admissible shift difference with a proven
// saturated support. The assigned upper-row indices are disjoint between shards.
int main(int argc, char** argv) {
    if (argc != 7) throw std::runtime_error("expected support, parity, smax, tmax, shard, shards");
    std::ifstream input(argv[1]);
    mpz_class support;
    if (!(input >> support) || support < 1) throw std::runtime_error("invalid support");
    const int parity=std::stoi(argv[2]), smax=std::stoi(argv[3]), tmax=std::stoi(argv[4]);
    const int shard=std::stoi(argv[5]), shards=std::stoi(argv[6]);
    if (parity<0 || parity>1 || smax<2 || tmax<2 || shard<0 || shards<=shard)
        throw std::runtime_error("invalid rectangle or shard");
    std::vector<mpz_class> fib(std::max(smax,tmax)+1);
    fib[1]=1;
    for(std::size_t i=2;i<fib.size();++i) fib[i]=fib[i-1]+fib[i-2];
    std::set<mpz_class> unique;
    for(int s=2;s<=smax;++s) for(int t=2;t<=tmax;++t) {
        const int a=mpz_odd_p(fib[s].get_mpz_t()), b=mpz_odd_p(fib[t].get_mpz_t());
        if((a || b) && (a+b)%2!=parity) unique.insert(fib[s]+fib[t]*fib[t]);
    }
    const std::vector<mpz_class> values(unique.begin(),unique.end());
    constexpr std::size_t blockSize=256;
    std::array<mpz_class,blockSize> tree;
    std::map<mpz_class,std::array<std::uint64_t,3>> found;
    std::uint64_t pairs=0,positive=0;
    mpz_class group,delta,hit;
    for(std::size_t j=1;j<values.size();++j) {
        if(j%shards!=static_cast<unsigned>(shard)) continue;
        for(std::size_t begin=0;begin<j;begin+=blockSize) {
            const std::size_t count=std::min(blockSize,j-begin);
            pairs+=count;
            for(std::size_t k=0;k<count;++k) tree[k]=values[j]-values[begin+k];
            for(std::size_t n=count;n>1;n=(n+1)/2) {
                for(std::size_t k=0;k<n/2;++k) tree[k]=tree[2*k]*tree[2*k+1];
                if(n%2) tree[n/2]=tree[n-1];
            }
            mpz_gcd(group.get_mpz_t(),tree[0].get_mpz_t(),support.get_mpz_t());
            if(group==1) continue;
            // For every delta in this block, gcd(delta,group) equals
            // gcd(delta,support) because delta divides the block product.
            for(std::size_t i=begin;i<begin+count;++i) {
                delta=values[j]-values[i];
                mpz_gcd(hit.get_mpz_t(),delta.get_mpz_t(),group.get_mpz_t());
                if(hit==1) continue;
                ++positive;
                auto [it, fresh]=found.try_emplace(hit,std::array<std::uint64_t,3>{0,i,j});
                ++it->second[0];
            }
        }
    }
    std::cout<<"{\"parity\":"<<parity<<",\"smax\":"<<smax<<",\"tmax\":"<<tmax
             <<",\"shard\":"<<shard<<",\"shards\":"<<shards<<",\"rows\":"<<values.size()
             <<",\"pairs\":"<<pairs<<",\"positive\":"<<positive<<",\"types\":[";
    bool first=true;
    for(const auto& [d,rec]:found) {
        if(!first) std::cout<<",";
        first=false;
        std::cout<<"[\""<<d<<"\","<<rec[0]<<","<<rec[1]<<","<<rec[2]<<"]";
    }
    std::cout<<"]}\n";
}
