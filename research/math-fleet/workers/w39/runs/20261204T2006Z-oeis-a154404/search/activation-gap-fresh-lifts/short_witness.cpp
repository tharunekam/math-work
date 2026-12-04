// Keep the frozen deterministic uint64 primality test and offset generator unchanged.
#define main frozen_bulk_witness_main
#include "../milestone-ap-union/bulk_witness.cpp"
#undef main

#include <map>

struct Guard { unsigned q, inv; };
struct Phase { U modulus,residue,first,last,count; unsigned projected; };

std::vector<unsigned> short_prime_table(){
    std::vector<unsigned> out;
    for(unsigned q=3;q<=997;q+=2)
        if(prime(q))out.push_back(q);
    return out;
}

std::vector<Guard> guards(U modulus,const std::vector<unsigned>& small){
    std::vector<Guard> out;
    for(unsigned q:small)if(modulus%q)out.push_back({q,inverse(modulus%q,q)});
    return out;
}

std::vector<unsigned> possible(const Phase& ph,const std::vector<U>& full){
    std::vector<unsigned> kept;
    unsigned coprime=0;
    for(unsigned j=0;j<full.size();++j){
        U x=full[j],z0=ph.first-x,g=std::gcd(z0,ph.modulus);
        if(g==1)++coprime;
        // Every later residual has the same divisor and grows with the progression.
        if(g==1 || g>=z0)kept.push_back(j);
    }
    if(coprime!=ph.projected)throw std::runtime_error("unexpected CRT projection");
    return kept;
}

void one(const Phase& ph,unsigned id,const std::vector<U>& full,
         const std::vector<Guard>& small,std::ofstream& out,Hasher& entire){
    const auto kept=possible(ph,full);
    std::vector<unsigned char> hits(ph.count),composite(ph.count);
    std::vector<std::array<uint16_t,5>> rows(ph.count);
    for(auto& row:rows)row.fill(UINT16_MAX);
    U remaining=ph.count,tests=0,full_rechecks=0;
    for(unsigned j:kept){
        if(!remaining)break;
        const U z0=ph.first-full[j];
        if(!(z0&1))continue;
        std::fill(composite.begin(),composite.end(),0);
        for(const auto& g:small){
            const U q=g.q;
            U idx=((q-z0%q)*g.inv)%q;
            for(;idx<ph.count;idx+=q){
                if(z0+idx*ph.modulus!=q)composite[idx]=1;
            }
        }
        for(U k=0;k<ph.count;++k)if(hits[k]<5 && !composite[k]){
            ++tests;
            if(prime(z0+k*ph.modulus)){
                rows[k][hits[k]++]=j;
                if(hits[k]==5)--remaining;
            }
        }
    }
    Hasher phase;
    std::array<U,6> hist{};
    std::vector<unsigned char> bytes;bytes.reserve(11*16384);
    auto flush=[&](){
        if(bytes.empty())return;
        out.write(reinterpret_cast<const char*>(bytes.data()),bytes.size());
        phase.add(bytes.data(),bytes.size());entire.add(bytes.data(),bytes.size());bytes.clear();
    };
    for(U k=0;k<ph.count;++k){
        U n=ph.first+k*ph.modulus;
        if(hits[k]<5){
            ++full_rechecks;
            uint16_t independent[5];
            unsigned count=complete_witnesses(n,full,5,independent);
            if(count!=hits[k])throw std::runtime_error("projected sieve disagrees with full traversal");
            std::copy(independent,independent+5,rows[k].begin());
            std::cout<<"{\"phase\":"<<id<<",\"n\":"<<n<<",\"exact_below_five\":"<<count<<"}\n";
        }
        ++hist[hits[k]];
        bytes.push_back(hits[k]);
        for(unsigned j:rows[k]){bytes.push_back(j&255);bytes.push_back(j>>8);}
        if(bytes.size()==11*16384)flush();
    }
    flush();if(!out)throw std::runtime_error("witness stream write failed");
    std::cout<<"{\"phase\":"<<id<<",\"first\":"<<ph.first<<",\"last\":"<<ph.last
             <<",\"modulus\":"<<ph.modulus<<",\"residue\":"<<ph.residue<<",\"members\":"<<ph.count
             <<",\"coprime_projection\":"<<ph.projected<<",\"retained_with_equality\":"<<kept.size()
             <<",\"strong_primality_calls\":"<<tests<<",\"all_offset_rechecks\":"<<full_rechecks
             <<",\"sha256\":\""<<phase.finish()<<"\",\"histogram_clamped\":[";
    for(unsigned i=0;i<hist.size();++i)std::cout<<(i?",":"")<<hist[i];
    std::cout<<"]}\n"<<std::flush;
}

int main(int argc,char** argv){
    try{
        if(argc!=5)throw std::invalid_argument("LO HI PHASES.tsv WITNESSES.bin");
        const U lo=parse(argv[1]),hi=parse(argv[2]);
        if(lo<5 || hi<lo)throw std::invalid_argument("bounds");
        auto full=offsets(hi-3);
        if(full.size()!=2135 || full.back()>lo-3)throw std::range_error("wrong fixed shift set");
        std::ifstream in(argv[3]);std::ofstream out(argv[4],std::ios::binary);
        if(!in || !out)throw std::runtime_error("cannot open input or output");
        const auto small=short_prime_table();std::map<U,std::vector<Guard>> cached;
        Hasher whole;unsigned id=0;U total=0;Phase ph;
        while(in>>ph.modulus>>ph.residue>>ph.first>>ph.last>>ph.count>>ph.projected){
            if(ph.modulus<2 || ph.modulus%2 || ph.residue>=ph.modulus || !ph.count ||
               ph.first<lo || ph.last>hi || ph.first%ph.modulus!=ph.residue ||
               W(ph.first)+W(ph.count-1)*ph.modulus!=ph.last)
                throw std::invalid_argument("phase invariant failed");
            auto [it,inserted]=cached.try_emplace(ph.modulus);
            if(inserted)it->second=guards(ph.modulus,small);
            one(ph,++id,full,it->second,out,whole);total+=ph.count;
        }
        if(!in.eof() || !id)throw std::runtime_error("empty or malformed plan");
        out.close();if(!out)throw std::runtime_error("cannot close output");
        std::cout<<"{\"phase_count\":"<<id<<",\"members\":"<<total<<",\"record_bytes\":11,"
                 <<"\"stream_sha256\":\""<<whole.finish()<<"\"}\n";
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
