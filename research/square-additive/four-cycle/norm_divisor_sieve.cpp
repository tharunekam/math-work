// Intersect reductions modulo good primes on the divisor set. The first
// four filters run on 64 candidates per word. Remaining tests use exact
// residues; GMP recovers the surviving positive divisors.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <gmpxx.h>
using Word=std::uint64_t;
using Residue=std::uint16_t;
struct Gate {
    unsigned p;
    std::string ok;
    std::vector<Word> mask;
};
struct PrimePower { unsigned long p; unsigned exponent; };
struct Half {
    std::vector<PrimePower> factors;
    std::vector<mpz_class> value;
    std::vector<std::vector<Residue>> residues;
    std::uint64_t cost=1;
    void extend(std::size_t k,const mpz_class &d) {
        if(k==factors.size()){value.push_back(d);return;}
        auto [p,e]=factors[k];mpz_class v=d;
        for(unsigned j=0;j<=e;++j){extend(k+1,v);if(j<e)v*=p;}
    }
    void build(const std::vector<Gate> &gates) {
        value.reserve(cost);extend(0,mpz_class(1));residues.resize(gates.size());
        for(std::size_t i=0;i<gates.size();++i) {
            auto &v=residues[i];v.reserve(cost);
            for(const auto &x:value)v.push_back(mpz_fdiv_ui(x.get_mpz_t(),gates[i].p));
        }
    }
};
int main() {
    std::size_t nf,ng;
    if(!(std::cin>>nf>>ng)||ng<4)return 2;
    std::vector<PrimePower> factors(nf);
    for(auto &f:factors)if(!(std::cin>>f.p>>f.exponent)||f.p<2)return 3;
    std::vector<Gate> gates(ng);
    for(auto &g:gates)if(!(std::cin>>g.p>>g.ok)||g.p>=65536||g.ok.size()!=g.p)return 4;
    std::sort(factors.begin(),factors.end(),[](auto x,auto y){return x.exponent>y.exponent;});
    Half halves[2];
    for(auto f:factors){auto &h=halves[halves[0].cost>halves[1].cost];h.factors.push_back(f);h.cost*=f.exponent+1;}
    for(auto &h:halves)h.build(gates);
    auto &left=halves[0].cost>=halves[1].cost?halves[0]:halves[1];
    auto &right=halves[0].cost>=halves[1].cost?halves[1]:halves[0];
    const std::size_t words=(right.cost+63)/64;
    for(std::size_t j=0;j<4;++j) {
        auto &g=gates[j];g.mask.assign(g.p*words,0);
        for(unsigned residue=1;residue<g.p;++residue) {
            Word *mask=g.mask.data()+residue*words;
            for(std::size_t z=0;z<right.cost;++z)
                if(g.ok[(residue*right.residues[j][z])%g.p]=='1')mask[z/64]|=Word(1)<<(z%64);
        }
    }
    Word count=0,first=0;
    for(std::size_t i=0;i<left.cost;++i) {
        std::array<const Word*,4> m;
        for(std::size_t j=0;j<m.size();++j)m[j]=gates[j].mask.data()+left.residues[j][i]*words;
        for(std::size_t w=0;w<words;++w) {
            Word x=m[0][w]&m[1][w]&m[2][w]&m[3][w];
            while(x) {
                const std::size_t z=w*64+__builtin_ctzll(x);
                x&=x-1;++first;
                std::size_t j=4;
                for(;j<ng;++j){
                    const auto &g=gates[j];
                    if(g.ok[(unsigned(left.residues[j][i])*right.residues[j][z])%g.p]!='1')break;
                }
                if(j==ng){++count;std::cout<<left.value[i]*right.value[z]<<'\n';}
            }
        }
    }
    std::cerr<<left.cost*right.cost<<' '<<first<<' '<<count<<'\n';
    return 0;
}
