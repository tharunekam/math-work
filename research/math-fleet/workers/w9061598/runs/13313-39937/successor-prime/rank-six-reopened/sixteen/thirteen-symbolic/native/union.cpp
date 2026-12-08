#define main original_single_sweep_main
#include "sweep.cpp"
#undef main
#include <gmpxx.h>
#include <sstream>

// R = 2^64. Starting from 2^115 and reducing six positive squares gives
// exponent 64*115 - 63*64 = 3328 in the ordinary residue representation.
static bool positive_power_hit(u64 r) {
    u64 inverse = 1;
    for (unsigned i=0;i<3;++i) inverse *= 2-r*inverse;
    u64 x = static_cast<u64>((u128{1}<<115)%r);
    for (unsigned i=0;i<6;++i) {
        const u128 square = u128{x}*x;
        const u64 correction = static_cast<u64>(square)*(u64{0}-inverse);
        x = static_cast<u64>((square+u128{correction}*r)>>64);
        if (x>=r) x-=r;
    }
    return x==r-1;
}

static mpz_class integer(u64 n) {
    mpz_class x;
    mpz_import(x.get_mpz_t(),1,1,sizeof(n),0,0,&n);
    return x;
}

static const mpz_class& exact_cofactor() {
    static const mpz_class value=[](){
        const mpz_class numerator=(mpz_class{1}<<3328)+1;
        const mpz_class denominator=((mpz_class{1}<<256)+1)*13313*39937;
        if (numerator%denominator!=0) throw std::runtime_error("inexact cofactor");
        return mpz_class(numerator/denominator);
    }();
    return value;
}

static bool direct_power(u64 r) {
    const auto modulus=integer(r);
    mpz_class base=2,result;
    mpz_powm_ui(result.get_mpz_t(),base.get_mpz_t(),3328,modulus.get_mpz_t());
    return result+1==modulus;
}

using Wheels=std::vector<std::vector<Table>>;
static Receipt scan_union(const Wheels& wheels,u64 active,u64 low,u64 high) {
    Receipt out;
    if (high<low) return out;
    if (low<100000 || high>14434614190289ULL || 13313+39936*high>=(u64{1}<<63) || !active)
        throw std::runtime_error("uncertified analytical range");
    constexpr std::size_t capacity=2048;
    std::array<u64,capacity> any{},local{};
    for (u64 base=low/64;base<=high/64;) {
        const auto length=static_cast<std::size_t>(std::min<u64>(capacity,high/64-base+1));
        std::fill_n(any.begin(),length,u64{0});
        for (unsigned id=0;id<wheels.size();++id) if (active&(u64{1}<<id)) {
            std::fill_n(local.begin(),length,~u64{0});
            for (const auto& table:wheels[id]) {
                std::size_t offset=base%table.period,done=0;
                while (done<length) {
                    const auto span=std::min<std::size_t>(table.period-offset,length-done);
                    for (std::size_t i=0;i<span;++i) local[done+i]&=table.masks[offset+i];
                    done+=span;offset=0;
                }
            }
            for (std::size_t i=0;i<length;++i) any[i]|=local[i];
        }
        if (base==low/64) any.front()&=~u64{0}<<(low%64);
        if (base+length-1==high/64) any[length-1]&=~u64{0}>>(63-high%64);
        for (std::size_t idx=0;idx<length;++idx) {
            u64 mask=any[idx];
            while (mask) {
                const u64 k=64*(base+idx)+std::countr_zero(mask),r=13313+39936*k;
                ++out.candidates;out.parameterSum+=k;out.checksum^=k;
                if (exact_power_hit(r)) {
                    out.congruenceHits.push_back(k);
                    if (!direct_power(r)) throw std::runtime_error("GMP positive-power mismatch");
                    if (exact_cofactor()%integer(r)==0) out.divisors.push_back(k);
                }
                mask&=mask-1;
            }
        }
        base+=length;
    }
    return out;
}

static void check_controls(const Wheels& wheels,const std::vector<Case>& cases) {
    for (u64 r:{13313ULL,39937ULL,1238926361552897ULL})
        if (!positive_power_hit(r)||!direct_power(r)) throw std::runtime_error("missing planted factor");
    const auto primitive=integer(13313);
    if (exact_cofactor()%primitive!=9312) throw std::runtime_error("incorrect GMP cofactor");
    for (u64 i=0;i<10000;++i) {
        const u64 r=13313+39936*(112770423362ULL+i*1432310000ULL);
        if (positive_power_hit(r)!=direct_power(r) || exact_power_hit(r)!=direct_power(r)) throw std::runtime_error("positive-power control");
    }
    for (u64 active:std::array<u64,6>{1ULL,11ULL,80ULL,15ULL,130ULL,(1ULL<<42)|(1ULL<<28)|1ULL})
      for (u64 start:{451081693447ULL,451081693504ULL,451081693503ULL}) {
        const auto last=start+4901;
        const auto joined=scan_union(wheels,active,start,last);
        u64 n=0,sum=0,checksum=0;
        for (u64 k=start;k<=last;++k) {
            const u64 r=13313+39936*k;bool survives=false;
            for (unsigned i=0;i<cases.size();++i) if (active&(u64{1}<<i)) {
                bool valid=true;
                for (const auto& group:primeGroups) for (int p:group) if(p) {
                    const u64 v=r%p;
                    if (!v || (cases[i].j*v+p-1)%p==0 ||
                        (cases[i].slope*v+p-cases[i].subtract%p)%p==0) valid=false;
                }
                survives|=valid;
            }
            if (survives) {++n;sum+=k;checksum^=k;}
        }
        if (joined.candidates!=n || joined.parameterSum!=sum || joined.checksum!=checksum)
            throw std::runtime_error("union masks or end bounds differ from direct enumeration");
    }
}

static std::string vector_json(const std::vector<u64>& values) {
    std::ostringstream out;out<<"[";
    for(std::size_t i=0;i<values.size();++i)out<<(i?",":"")<<values[i];
    out<<"]";return out.str();
}

int main(int argc,char** argv) {
    if(argc!=7) throw std::runtime_error("expected cases, segments, shard, shard count, threads, output");
    std::ifstream original(argv[1]),plan(argv[2]);std::ofstream out(argv[6]);
    if(!original || !plan || !out)throw std::runtime_error("unable to open inputs or output");
    const u64 shard=std::stoull(argv[3]),parts=std::stoull(argv[4]),cpus=std::stoull(argv[5]);
    if(!parts || shard>=parts || !cpus || cpus>32)throw std::runtime_error("invalid split");
    std::vector<Case> cases;Wheels wheels;Case s{};
    while(original>>s.j>>s.slope>>s.subtract>>s.low>>s.high){cases.push_back(s);wheels.push_back(tables(s));}
    if(cases.size()!=43 || !original.eof())throw std::runtime_error("wrong immutable case manifest");
    check_controls(wheels,cases);
    std::cout<<"UNION_CONTROL_OK: 10000 GMP powers, 3 planted factors, 18 direct union boundary checks\n"<<std::flush;
    u64 a,b,mask;unsigned idx=0;
    while(plan>>a>>b>>mask) {
        if(a>b || !mask || mask>=(u64{1}<<cases.size()))throw std::runtime_error("invalid segment");
        const u64 width=b-a+1;
        auto boundary=[&](u64 i,u64 n){return a+static_cast<u64>(u128{width}*i/n);};
        std::vector<Receipt> results(cpus);std::vector<std::thread> threads;
        for (u64 i=0;i<cpus;++i)threads.emplace_back([&,i]{
            results[i]=scan_union(wheels,mask,boundary(shard*cpus+i,parts*cpus),
                boundary(shard*cpus+i+1,parts*cpus)-1);
        });
        for(auto& t:threads)t.join();
        Receipt result;
        for (const auto& r:results){result.candidates+=r.candidates;result.parameterSum+=r.parameterSum;
            result.checksum^=r.checksum;result.congruenceHits.insert(result.congruenceHits.end(),r.congruenceHits.begin(),r.congruenceHits.end());
            result.divisors.insert(result.divisors.end(),r.divisors.begin(),r.divisors.end());}
        const auto l=boundary(shard,parts),h=boundary(shard+1,parts)-1;
        std::ostringstream receipt;receipt<<"{\"segment\":"<<idx<<",\"shard\":"<<shard<<",\"parts\":"<<parts<<",\"mask\":"<<mask
             <<",\"lo\":"<<l<<",\"hi\":"<<h<<",\"candidates\":"<<result.candidates
             <<",\"sumMod64\":\""<<result.parameterSum<<"\",\"xor\":\""<<result.checksum
             <<"\",\"powerHits\":"<<vector_json(result.congruenceHits)<<",\"divisors\":"<<vector_json(result.divisors)<<"}";
        out<<receipt.str()<<"\n"<<std::flush;std::cout<<"E1052_GMP_UNION "<<receipt.str()<<"\n"<<std::flush;++idx;
    }
    if(idx!=40 || !plan.eof())throw std::runtime_error("incomplete segment table");
    return 0;
}
