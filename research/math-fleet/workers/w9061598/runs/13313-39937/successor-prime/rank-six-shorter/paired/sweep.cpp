#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

using u64 = std::uint64_t;
using u128 = __uint128_t;

struct Case {
    u64 j, slope, subtract, low, high;
};

struct Table {
    unsigned period;
    std::vector<u64> masks;
};

struct Receipt {
    u64 candidates = 0, checksum = 0, parameterSum = 0;
    std::vector<u64> congruenceHits, divisors;
};

constexpr std::array<std::array<int,4>,9> primeGroups = {{
    {{5,7,11,17}}, {{19,23,29,0}}, {{31,37,41,0}}, {{43,47,0,0}},
    {{53,59,0,0}}, {{61,67,0,0}}, {{71,73,0,0}}, {{79,83,0,0}},
    {{89,97,0,0}}
}};

bool exact_power_hit(u64 r) {
    // r = 1 mod 1024. Three Newton iterations lift the inverse to 80 bits.
    u64 inverse = 1;
    for (int i=0; i<3; ++i) inverse *= 2-r*inverse;
    const u64 negativeInverse = 0-inverse;
    // Six Montgomery squares give 2^(-3328) since (11-64)*64+64 = -3328.
    u64 x = 2048;
    for (int i=0; i<6; ++i) {
        const u128 square = static_cast<u128>(x)*x;
        const u64 correction = static_cast<u64>(square)*negativeInverse;
        const u128 sum = square+static_cast<u128>(correction)*r;
        x = static_cast<u64>(sum>>64);
        if (x>=r) x -= r;
    }
    return x==r-1;
}

const std::array<u64,48>& cofactor() {
    // For X=2^256, (X^13+1)/(X+1)=1+sum_{i=1}^6 X^(2i-1)(X-1).
    // Each summand sets a disjoint run of 256 consecutive bits.
    static const auto c = [] {
        std::array<u64,48> limbs{};
        limbs[0]=1;
        for(unsigned i=1;i<=6;++i)
            for(unsigned t=0;t<4;++t) limbs[4*(2*i-1)+t]=~u64(0);
        for(const u64 divisor:{13313ULL,39937ULL}) {
            u64 remainder=0;
            for(std::size_t i=limbs.size();i-->0;) {
                const u128 current=(static_cast<u128>(remainder)<<64)+limbs[i];
                limbs[i]=static_cast<u64>(current/divisor);
                remainder=static_cast<u64>(current%divisor);
            }
            if(remainder!=0) throw std::runtime_error("nonintegral fixed cofactor");
        }
        return limbs;
    }();
    return c;
}

u64 cofactor_remainder(u64 r) {
    u64 remainder=0;
    const auto& c=cofactor();
    for(std::size_t i=c.size();i-->0;)
        remainder=static_cast<u64>(((static_cast<u128>(remainder)<<64)+c[i])%r);
    return remainder;
}

std::vector<Table> tables(const Case& s) {
    std::vector<Table> out;
    for (const auto& primes:primeGroups) {
        unsigned n=1;
        for (const auto p:primes) if (p) n*=p;
        std::vector<unsigned char> ok(n,1);
        for (const auto p:primes) {
            if (!p) continue;
            for (int k=0;k<p;++k) {
                const u64 r=13313+39936ULL*k;
                if (r%p && (s.j*r-1)%p && (s.slope*r-s.subtract)%p)
                    continue;
                for(unsigned h=k;h<n;h+=p) ok[h]=0;
            }
        }
        Table t{n,std::vector<u64>(n)};
        unsigned k=0;
        for (unsigned block=0;block<n;++block) {
            u64 mask=0;
            for(unsigned bit=0;bit<64;++bit) {
                mask|=static_cast<u64>(ok[k])<<bit;
                if (++k==n) k=0;
            }
            t.masks[block]=mask;
        }
        out.push_back(std::move(t));
    }
    return out;
}

Receipt scan(const Case& s,const std::vector<Table>& ts,u64 low,u64 high) {
    Receipt out;
    if (high<low) return out;
    if (s.slope*(13313+39936*low)-s.subtract<=97 || 13313+39936*high>=(1ULL<<57))
        throw std::runtime_error("cofactor or small-prime bounds violated");
    constexpr std::size_t blockCount=2048;
    std::array<u64,blockCount> masks{};
    // Blocks carry exactly the integers 64*block through 64*block+63.
    for (u64 base=low/64; base<=high/64;) {
        const std::size_t length=std::min<u64>(blockCount,high/64-base+1);
        std::fill_n(masks.begin(),length,~u64(0));
        for (const auto& t:ts) {
            std::size_t pos=base%t.period, done=0;
            while (done<length) {
                const auto span=std::min<std::size_t>(t.period-pos,length-done);
                for(std::size_t i=0;i<span;++i) masks[done+i]&=t.masks[pos+i];
                done+=span;
                pos=0;
            }
        }
        if (base==low/64) masks[0]&=~u64(0)<<(low%64);
        if (base+length-1==high/64) masks[length-1]&=~u64(0)>>(63-high%64);
        for (std::size_t i=0;i<length;++i) {
            u64 bits=masks[i];
            while(bits) {
                const unsigned bit=std::countr_zero(bits);
                const u64 k=64*(base+i)+bit, r=13313+39936*k;
                ++out.candidates;
                out.checksum^=k;
                out.parameterSum+=k;
                if (exact_power_hit(r)) {
                    out.congruenceHits.push_back(k);
                    if(cofactor_remainder(r)==0) out.divisors.push_back(k);
                }
                bits&=bits-1;
            }
        }
        base+=length;
    }
    return out;
}

void self_test() {
    if(cofactor_remainder(13313ULL)!=9312ULL) throw std::runtime_error("cofactor limb check");
    if(cofactor_remainder(39937ULL)!=8941ULL) throw std::runtime_error("cofactor limb check");
    if(cofactor_remainder(5629500686698497ULL)!=3558047284674242ULL) throw std::runtime_error("cofactor limb check");
    if(cofactor_remainder(97282587276893569ULL)!=71671131657751062ULL) throw std::runtime_error("cofactor limb check");
    if(cofactor_remainder(2305843009213693951ULL)!=1262273838951194115ULL) throw std::runtime_error("cofactor limb check");
    const auto direct=[](u64 r) {
        u64 result=1, base=2;
        for(unsigned exponent=3328;exponent;exponent/=2) {
            if(exponent%2) result=static_cast<u64>(static_cast<u128>(result)*base%r);
            base=static_cast<u64>(static_cast<u128>(base)*base%r);
        }
        return result==r-1;
    };
    for (const u64 r:{13313ULL,39937ULL,1238926361552897ULL})
        if (!exact_power_hit(r) || !direct(r)) throw std::runtime_error("lost known factor");
    for (u64 k=0;k<20000;++k) {
        const u64 r=13313+39936*(56385211681ULL+1241237*k);
        if (exact_power_hit(r)!=direct(r)) throw std::runtime_error("modular disagreement");
    }
    for (const Case s:std::array<Case,3>{{{4,16,1,0,0},{4,8,3,0,0},{64,128,3,0,0}}}) {
        auto ts=tables(s);
        for (const auto lo:{56385211681ULL,56385211712ULL,56385211775ULL}) {
            const u64 hi=lo+17039;
            const auto fast=scan(s,ts,lo,hi);
            u64 count=0, sum=0, seed=0;
            std::vector<u64> hits;
            for (u64 k=lo;k<=hi;++k) {
                const u64 r=13313+39936*k;
                bool ok=true;
                for (const auto& group:primeGroups)
                    for(const auto p:group)
                        if(p && (!(r%p) || !((s.j*r-1)%p) || !((s.slope*r-s.subtract)%p))) ok=false;
                if(ok) { ++count; sum+=k; seed^=k; if(direct(r)) hits.push_back(k); }
            }
            if (fast.candidates!=count || fast.parameterSum!=sum || fast.checksum!=seed ||
                fast.congruenceHits!=hits) throw std::runtime_error("segmented sieve discrepancy");
        }
    }
}

void array_json(std::ostream& o,const std::vector<u64>& a) {
    o<<"[";
    for(std::size_t i=0;i<a.size();++i) o<<(i?",":"")<<a[i];
    o<<"]";
}

int main(int argc,char** argv) {
    if (argc==2 && std::string(argv[1])=="--self-test") {
        self_test();
        std::cout<<"Montgomery, planted divisors, reference modular powering, sieve and endpoint tests passed\n";
        return 0;
    }
    if (argc!=6) throw std::runtime_error("expected case-table shard total threads output path");
    const u64 shard=std::stoull(argv[2]),total=std::stoull(argv[3]),cpus=std::stoull(argv[4]);
    if(!total || shard>=total || !cpus || cpus>64) throw std::runtime_error("bad partition");
    (void)cofactor();
    std::ifstream manifest(argv[1]); std::ofstream out(argv[5]);
    if(!manifest || !out) throw std::runtime_error("missing input/output");
    Case s; unsigned id=0;
    while(manifest>>s.j>>s.slope>>s.subtract>>s.low>>s.high) {
        const auto ts=tables(s);
        const u64 width=s.high-s.low+1;
        const auto endpoint=[&](u64 n,u64 den){return s.low+static_cast<u64>(static_cast<u128>(width)*n/den);};
        const u64 a=endpoint(shard,total),b=endpoint(shard+1,total)-1;
        std::vector<std::thread> work;
        std::vector<Receipt> results(cpus);
        for(u64 k=0;k<cpus;++k) work.emplace_back([&,k]{
            const auto l=endpoint(shard*cpus+k,total*cpus);
            const auto h=endpoint(shard*cpus+k+1,total*cpus)-1;
            results[k]=scan(s,ts,l,h);
        });
        for(auto& thread:work) thread.join();
        Receipt r;
        for(const auto& z:results) {
            r.candidates+=z.candidates; r.parameterSum+=z.parameterSum; r.checksum^=z.checksum;
            r.congruenceHits.insert(r.congruenceHits.end(),z.congruenceHits.begin(),z.congruenceHits.end());
            r.divisors.insert(r.divisors.end(),z.divisors.begin(),z.divisors.end());
        }
        out<<"{\"id\":"<<id<<",\"shard\":"<<shard<<",\"total\":"<<total<<",\"firstK\":"<<a<<",\"lastK\":"<<b
           <<",\"parameters\":"<<(b-a+1)<<",\"candidates\":"<<r.candidates<<",\"xor\":\""<<r.checksum
           <<"\",\"sumMod64\":\""<<r.parameterSum<<"\",\"congruenceHits\":";
        array_json(out,r.congruenceHits); out<<",\"divisors\":"; array_json(out,r.divisors); out<<"}\n"<<std::flush;
        std::cout<<"case "<<id<<", shard "<<shard<<", closed ["<<a<<","<<b<<"] : "<<r.candidates
                 <<" exact modular tests, "<<r.divisors.size()<<" cofactor divisors\n"<<std::flush;
        ++id;
    }
    if(id!=10 || !manifest.eof()) throw std::runtime_error("invalid case table");
}
