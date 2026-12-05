#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
#include <openssl/sha.h>

using U = std::uint64_t;
using W = unsigned __int128;

constexpr U maximum_target = 50004294967296ULL;
constexpr U dense_shift_limit = U{1} << 25;
constexpr U chunk_length = U{1} << 20;
constexpr U odd_tile = U{1} << 20;

static void require(bool yes, const char* why) {
    if (!yes) throw std::runtime_error(why);
}

static U sqrt_floor(U n) {
    U x = static_cast<U>(std::sqrt(static_cast<long double>(n)));
    while (x+1 <= n/(x+1)) ++x;
    while (x && x > n/x) --x;
    return x;
}

static std::vector<std::uint32_t> base_primes(U n) {
    const U limit = sqrt_floor(n);
    std::vector<unsigned char> live(limit/2+1,1);
    live[0]=0;
    for (U p=3; p<=limit/p; p+=2) {
        if (!live[p/2]) continue;
        for (U k=p*p; k<=limit; k+=2*p) live[k/2]=0;
    }
    std::vector<std::uint32_t> primes;
    for (U p=3; p<=limit; p+=2) if (live[p/2]) primes.push_back(p);
    return primes;
}

class OddPrimes {
    U first_, last_, count_;
    std::vector<U> words_;
public:
    OddPrimes(U lo, U hi, U cap, const std::vector<std::uint32_t>& primes) {
        first_ = std::max<U>(3, lo>cap ? lo-cap : 3);
        if (!(first_&1)) ++first_;
        last_ = hi-(1-(hi&1));
        count_ = first_<=last_ ? (last_-first_)/2+1 : 0;
        const U used = (count_+63)/64;
        words_.assign(used+2,0);
        std::fill(words_.begin(),words_.begin()+used,~U{0});
        if (count_%64) words_[used-1] &= (U{1}<<(count_%64))-1;
        std::vector<U> next(primes.size());
        for (std::size_t i=0; i<primes.size(); ++i) {
            U p=primes[i];
            U m=std::max(p*p, ((first_+p-1)/p)*p);
            if (!(m&1)) m+=p;
            next[i]=(m-first_)/2;
        }
        for (U off=0; off<count_; off+=odd_tile) {
            const U stop=std::min(off+odd_tile,count_);
            for (std::size_t i=0; i<primes.size(); ++i) {
                U j=next[i], p=primes[i];
                for (; j<stop; j+=p) words_[j/64] &= ~(U{1}<<(j%64));
                next[i]=j;
            }
        }
    }
    bool contains(U n) const { return n>=first_ && n<=last_ && (n&1); }
    bool prime(U n) const {
        if (!contains(n)) return false;
        U i=(n-first_)/2;
        return (words_[i/64]>>(i%64))&1;
    }
    U aligned(U n, U shift) const {
        if (n < shift+first_) {
            U off=(shift+first_-n)/2;
            return off>=64 ? 0 : words_[0]<<off;
        }
        U i=(n-shift-first_)/2;
        if (i>=count_) return 0;
        U w=i/64, bit=i%64;
        return bit ? (words_[w]>>bit)|(words_[w+1]<<(64-bit)) : words_[w];
    }
    U first() const { return first_; }
    U last() const { return last_; }
};

static std::pair<W,W> fib_pair(unsigned s) {
    if (!s) return {0,1};
    auto [a,b]=fib_pair(s/2);
    W c=a*(2*b-a), d=a*a+b*b;
    return s%2 ? std::pair<W,W>{d,c+d} : std::pair<W,W>{c,d};
}

static W catalan_binomial(unsigned t) {
    W b=1;
    for (unsigned j=1; j<=t; ++j) {
        W z=b*(t+j);
        require(z%j==0,"nonintegral binomial step");
        b=z/j;
    }
    require(b%(t+1)==0,"nonintegral Catalan");
    return b/(t+1);
}

static U order_key(U x) {
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}

struct Shift { U sum; std::uint16_t id; };

class Offsets {
public:
    std::vector<U> fib{0,1}, cat{1};
    std::vector<Shift> all;
    std::array<std::vector<Shift>,2> fast;
    Offsets(U high,U cap) {
        for (unsigned s=2;;++s) {
            W f=fib_pair(s).first;
            if (f>high-3) break;
            fib.push_back(static_cast<U>(f));
        }
        for (unsigned t=1;;++t) {
            W c=catalan_binomial(t);
            if (c>high-3) break;
            cat.push_back(static_cast<U>(c));
        }
        require(fib.size()<=1024 && cat.size()<=64,"witness encoding overflow");
        for (unsigned s=2; s<fib.size(); ++s)
            for (unsigned t=1; t<cat.size(); ++t) {
                U u=fib[s]+cat[t];
                if (u<=high-3) all.push_back({u,static_cast<std::uint16_t>((s<<6)|t)});
            }
        std::sort(all.begin(),all.end(),[](auto a,auto b){
            return std::pair{a.sum,a.id}<std::pair{b.sum,b.id};
        });
        U previous=std::numeric_limits<U>::max();
        for (auto z: all) {
            if (z.sum>cap) break;
            if (z.sum!=previous) fast[1-(z.sum&1)].push_back(z);
            previous=z.sum;
        }
        for (auto& row:fast) std::sort(row.begin(),row.end(),[](auto a,auto b){
            return std::pair{order_key(a.sum),a.sum}<std::pair{order_key(b.sum),b.sum};
        });
    }
};

// Returns zero for a proven prime, or an actual divisor for a composite > 1.
static U divisor(U n,const std::vector<std::uint32_t>& primes) {
    require(n>=3,"invalid trial input");
    if (!(n&1)) return 2;
    for (U p:primes) {
        if (p*p>n) break;
        if (n%p==0) return p;
    }
    return 0;
}

static std::string sha256(const std::vector<unsigned char>& bytes) {
    unsigned char digest[SHA256_DIGEST_LENGTH];
    require(SHA256(bytes.data(),bytes.size(),digest)!=nullptr,"SHA256 failed");
    std::ostringstream out;
    for (auto v:digest) out<<std::hex<<std::setw(2)<<std::setfill('0')<<static_cast<unsigned>(v);
    return out.str();
}

struct Chunk { U lo,hi,represented,fallback,trials; std::string sha; };
struct SearchResult { std::vector<Chunk> chunks; std::vector<U> zeros; U represented=0,fallback=0,trials=0; };

static void zero_proof(U n, const Offsets& shifts, const std::vector<std::uint32_t>& primes, std::ostream& out) {
    out<<"{\"n\":"<<n<<",\"format\":\"[s,t,odd-or-even-residual,proper-factor]\",\"rows\":[";
    bool sep=false;
    for (auto z:shifts.all) {
        if (z.sum>n-3) break;
        U p=n-z.sum,f=divisor(p,primes);
        require(f>1 && f<p && p%f==0,"zero certificate found a prime");
        if(sep) out<<',';
        sep=true;
        out<<'['<<(z.id>>6)<<','<<(z.id&63)<<','<<p<<','<<f<<']';
    }
    // Residuals smaller than three cannot be odd primes. The index lists stop only
    // when monotone F_s or C_t individually exceed high-3.
    out<<"]}\n";
    require(bool(out),"zero proof write failed");
}

static SearchResult scan(U lo,U hi,U cap,U chunk_size,std::ostream& zero_out) {
    const auto primes=base_primes(hi);
    const OddPrimes table(lo,hi,cap,primes);
    const Offsets shifts(hi,cap);
    const U total=hi-lo+1,chunks=(total+chunk_size-1)/chunk_size;
    SearchResult result;
    for (U rev=chunks; rev>0; --rev) {
        const U begin=lo+(rev-1)*chunk_size, end=std::min(hi,begin+chunk_size-1);
        std::vector<unsigned char> labels(2*(end-begin+1),0);
        std::unordered_set<U> outside;
        U fallback=0,trials=0,represented=0;
        auto put=[&](U n,std::uint16_t id){
            U k=2*(n-begin);
            labels[k]=static_cast<unsigned char>(id&255);
            labels[k+1]=static_cast<unsigned char>(id>>8);
        };
        for (unsigned parity : {1u,0u}) {
            U n0=begin+((begin&1)!=parity);
            if(n0>end) continue;
            U length=(end-n0)/2+1;
            for (U off=0; off<length; off+=64) {
                U n0w=n0+2*off, bits=std::min<U>(64,length-off);
                U missing=bits==64 ? ~U{0} : (U{1}<<bits)-1;
                for (auto z:shifts.fast[parity]) {
                    U proved=missing & table.aligned(n0w,z.sum);
                    missing^=proved;
                    while(proved) {
                        unsigned b=std::countr_zero(proved);
                        put(n0w+2*b,z.id);
                        proved&=proved-1;
                    }
                    if(!missing) break;
                }
            }
        }
        for (U n=begin;n<=end;++n) {
            U k=2*(n-begin);
            unsigned id=labels[k]+(unsigned(labels[k+1])<<8);
            if (!id) {
                ++fallback;
                for (auto z:shifts.all) {
                    if (z.sum>n-3) break;
                    U p=n-z.sum;
                    if (!(p&1)) continue;
                    bool ok;
                    if(table.contains(p)) ok=table.prime(p);
                    else {
                        ++trials;
                        ok=divisor(p,primes)==0;
                        if(ok) outside.insert(p);
                    }
                    if(ok) { id=z.id; put(n,z.id); break; }
                }
            }
            if (!id) {
                zero_proof(n,shifts,primes,zero_out);
                result.zeros.push_back(n);
                continue;
            }
            // Scalar verification uses direct numeric indexing, independently of
            // the two-word offset extraction used to find dense witnesses.
            unsigned s=id>>6,t=id&63;
            require(s>=2 && s<shifts.fib.size() && t>=1 && t<shifts.cat.size(),"invalid indices");
            U u=shifts.fib[s]+shifts.cat[t];
            require(u<=n-3,"invalid witness sum");
            U p=n-u;
            require(p>=3 && (p&1) && (table.contains(p) ? table.prime(p) : outside.count(p)==1),
                    "scalar witness confirmation failed");
            ++represented;
        }
        result.chunks.push_back({begin,end,represented,fallback,trials,sha256(labels)});
        result.represented+=represented;
        result.fallback+=fallback;
        result.trials+=trials;
    }
    std::reverse(result.chunks.begin(),result.chunks.end());
    std::sort(result.zeros.begin(),result.zeros.end());
    require(result.represented+result.zeros.size()==total,"incomplete interval");
    return result;
}

static U decimal(const std::string& text) {
    require(!text.empty() && text.find_first_not_of("0123456789")==std::string::npos,"invalid decimal argument");
    std::size_t used=0;
    U n=std::stoull(text,&used);
    require(used==text.size(),"invalid decimal number");
    return n;
}

static void self_test() {
    auto reference=[](U n){
        if(n<2) return false;
        for(U i=2;i<=n/i;i++) if(n%i==0)return false;
        return true;
    };
    for (auto [lo,hi]:std::array<std::pair<U,U>,4>{{{5,5},{7,3000},{10000,10419},{100001,100369}}}) {
        auto ps=base_primes(hi);
        OddPrimes tab(lo,hi,73,ps);
        for(U n=tab.first();n<=tab.last();n+=2) require(tab.prime(n)==reference(n),"self-test sieve");
        for(unsigned par=0;par<2;par++) for(U u=1+par;u<100;u+=2) {
            U n=lo+((lo&1)!=par);
            for(;n<=hi;n+=47*2) {
                U bits=tab.aligned(n,u);
                for(U j=0;j<64;j++){
                    U target=n+2*j;
                    bool ok=target>=u && tab.prime(target-u);
                    require(bool((bits>>j)&1)==ok,"self-test aligned");
                }
            }
        }
    }
    auto f=Offsets(10000,5);
    require(f.fib.at(15)==610 && f.cat.at(6)==132,"self-test sequences");
    std::ostringstream zero;
    auto r=scan(5,143,2,17,zero);
    require(r.represented==139 && r.zeros.empty() && r.fallback>0,"self-test fallback");
    auto outside=scan(103,103,0,1,zero);
    require(outside.represented==1 && outside.zeros.empty() && outside.trials>0,
            "self-test exact out-of-table prime");
}

int main(int argc,char** argv) {
    try {
        if(argc==2 && std::string(argv[1])=="--self-test") { self_test(); return 0; }
        U lo=0,hi=0;
        std::filesystem::path out;
        for(int i=1;i<argc;i+=2) {
            require(i+1<argc,"option missing argument");
            std::string key=argv[i];
            if(key=="--lo") lo=decimal(argv[i+1]);
            else if(key=="--hi") hi=decimal(argv[i+1]);
            else if(key=="--output") out=argv[i+1];
            else throw std::runtime_error("unknown option "+key);
        }
        require(lo>=5 && lo<=hi && hi<=maximum_target && hi-lo+1<=(U{1}<<32) && !out.empty(),
                "invalid or unsupported interval");
        self_test();
        auto zeros_path=out;
        zeros_path.replace_extension(".zeros.jsonl");
        std::ofstream zero(zeros_path);
        require(bool(zero),"cannot open zero-certificate output");
        auto r=scan(lo,hi,dense_shift_limit,chunk_length,zero);
        zero.close();
        require(!zero.fail(),"cannot close zero-certificate output");
        std::ofstream json(out);
        require(bool(json),"cannot open report");
        json<<"{\"method\":\"independent odd-only packed tiled sieve, exact trial fallback, scalar witness replay\","
            <<"\"lo\":"<<lo<<",\"hi\":"<<hi<<",\"total\":"<<(hi-lo+1)
            <<",\"represented\":"<<r.represented<<",\"fallback_targets\":"<<r.fallback
            <<",\"outside_trial_calls\":"<<r.trials<<",\"dense_shift_limit\":"<<dense_shift_limit
            <<",\"chunk_length\":"<<chunk_length
            <<",\"digest_encoding\":\"SHA256 of (s*64+t) little-endian uint16 per ascending target, 0=zero\","
            <<"\"zero_details\":\""<<zeros_path.filename().string()<<"\",\"zeros\":[";
        for(std::size_t i=0;i<r.zeros.size();++i) json<<(i?",":"")<<r.zeros[i];
        json<<"],\"chunks\":[";
        for(std::size_t i=0;i<r.chunks.size();++i) {
            auto c=r.chunks[i];
            json<<(i?",":"")<<"{\"lo\":"<<c.lo<<",\"hi\":"<<c.hi<<",\"represented\":"<<c.represented
                <<",\"fallback\":"<<c.fallback<<",\"outside_trials\":"<<c.trials
                <<",\"sha256\":\""<<c.sha<<"\"}";
        }
        json<<"]}\n";
        json.close();
        require(!json.fail(),"cannot finalize report");
        std::cout<<"Independent coverage "<<lo<<".."<<hi<<" represented="<<r.represented
                 <<" zeros="<<r.zeros.size()<<" fallback="<<r.fallback<<"\n";
        return 0;
    } catch(const std::exception& e) { std::cerr<<e.what()<<"\n"; return 2; }
}
