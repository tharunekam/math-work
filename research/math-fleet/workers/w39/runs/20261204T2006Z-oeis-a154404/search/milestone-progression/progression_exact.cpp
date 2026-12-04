// Finite CRT search over the actual Fibonacci + Catalan offsets, independent of
// a particular preselected infinite wheel. Compile: g++ -std=c++20 -O3 -march=native.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U = uint64_t;
using W = __uint128_t;
using Bits = std::vector<U>;
constexpr U UMAX = std::numeric_limits<U>::max();

U parse(const char* s) {
    if (!*s || std::string(s).find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument("expected a decimal unsigned integer");
    return std::stoull(s);
}

U splitmix(U x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

U modpow(U a, U e, U n) {
    U x = 1;
    while (e) {
        if (e & 1) x = W(x) * a % n;
        a = W(a) * a % n;
        e >>= 1;
    }
    return x;
}

// Montgomery values are stored modulo odd n. The temporary sum can have
// 129 bits, so accumulate the upper halves in unsigned 128-bit arithmetic.
struct Montgomery {
    U n,neg_inv,one;
    explicit Montgomery(U value):n(value),neg_inv(1),one((-n)%n){
        for(unsigned i=0;i<6;++i)neg_inv*=2-n*neg_inv;
        neg_inv=-neg_inv;
    }
    U multiply(U a,U b)const{
        const W product=W(a)*b;
        const U k=U(product)*neg_inv;
        const W cancel=W(k)*n;
        const W result=W(U(product>>64))+U(cancel>>64)+(U(product)!=0);
        return U(result>=n?result-n:result);
    }
    U pow(U base,U exp)const {
        U a=W(base%n)*one%n;
        U x=one;
        while(exp){
            if(exp&1)x=multiply(x,a);
            a=multiply(a,a);
            exp>>=1;
        }
        return x;
    }
};
bool prime(U n) {
    if(n<2)return false;
    for(U p:{2,3,5,7,11,13,17,19,23,29,31,37})
        if(n%p==0)return n==p;
    const unsigned h=std::countr_zero(n-1);
    const U d=(n-1)>>h;
    const Montgomery m(n);
    for(U base:{2,325,9375,28178,450775,9780504,1795265022}){
        if(base%n==0)continue;
        U x=m.pow(base,d);
        if(x==m.one || x==n-m.one)continue;
        bool hit=false;
        for(unsigned j=1;j<h;++j){x=m.multiply(x,x);if(x==n-m.one){hit=true;break;}}
        if(!hit)return false;
    }
    return true;
}
std::vector<U> offsets(U top) {
    // Include each distinct positive Fibonacci value and each Catalan value
    // once: F1=F2=1, C0=C1=1. The counterexample concerns existence.
    std::vector<U> f, c, out;
    for (W a=1,b=2;a<=top;) {
        f.push_back(U(a)); W next=a+b; a=b; b=next;
    }
    W v=1;
    for (U t=1; v<=top; ++t) {
        c.push_back(U(v)); v=v*2*(2*t+1)/(t+2);
    }
    for (U a:f) for(U b:c) if (W(a)+b<=top) out.push_back(a+b);
    std::sort(out.begin(),out.end());
    out.erase(std::unique(out.begin(),out.end()),out.end());
    return out;
}

struct Wheel {
    unsigned p;
    size_t words;
    Bits table;
    Wheel(unsigned p_,const std::vector<U>& sums):p(p_),words((sums.size()+63)/64),table(p*words) {
        for(size_t i=0;i<sums.size();++i) table[(sums[i]%p)*words+i/64] |= U(1)<<(i%64);
    }
    const U* killed(U n) const {return &table[(n%p)*words];}
};

struct Node {U r; unsigned score; Bits live;};
struct Entry {U n; unsigned score;};
struct Child {U n; unsigned score; unsigned parent;};
template<class T> bool better(const T& a,const T& b) {
    if(a.score!=b.score) return a.score<b.score;
    return splitmix(a.n)<splitmix(b.n);
}
template<class T> void keep(std::vector<T>& v,size_t size) {
    if(v.size()>size){
        std::nth_element(v.begin(),v.begin()+size,v.end(),better<T>);
        v.resize(size);
    }
    std::sort(v.begin(),v.end(),better<T>);
}
unsigned count(const Bits& b) {
    unsigned t=0;for(U w:b)t+=std::popcount(w);return t;
}

std::vector<U> paid_primes(U n,const std::vector<U>& sums,unsigned cutoff) {
    // Exact pair enumeration. A residual equal to its screening prime is
    // admitted here, even if it was masked out by the heuristic ranking.
    std::vector<U> out;
    for (U s:sums) {
        if (n < 3 || s > n-3) break;
        U p=n-s;
        if ((p&1) && prime(p)) {
            out.push_back(p);
            if(out.size()>=cutoff) break;
        }
    }
    return out;
}

void exact(U n) {
    const auto sums=offsets(n);
    const auto ps=paid_primes(n,sums,UINT32_MAX);
    std::cout<<"{\"n\":"<<n<<",\"prime_shifts\":"<<ps.size()<<",\"odd_primes\":[";
    for(size_t i=0;i<ps.size();i++)std::cout<<(i?",":"")<<ps[i];
    std::cout<<"]}\n";
}

// Transpose the small-prime sieve along k in n=n0+M*k. Every row of a
// group gives the shifts divisible by at least one prime in that group.
struct alignas(64) Row { std::array<U,8> w{}; };
struct Group {
    std::vector<unsigned> primes;
    unsigned period=1, cursor=0;
    std::vector<Row> rows;
    void build(const std::vector<U>& sums,U first,U step) {
        rows.resize(period);
        for(unsigned p:primes){
            U inv=modpow(step%p,p-2,p);
            for(size_t j=0;j<sums.size();++j){
                unsigned root=((sums[j]%p+p-first%p)*inv)%p;
                for(unsigned k=root;k<period;k+=p)rows[k].w[j/64]|=U(1)<<(j%64);
            }
        }
    }
};
struct RatioDivisor {U p,inv,limit;};

Row filtered(const std::vector<Group>& groups,U k,const Row& active) {
    Row row=active;
    for(const Group& g:groups){
        const auto& mask=g.rows[k%g.period];
        for(size_t i=0;i<row.w.size();++i)row.w[i]&=~mask.w[i];
    }
    return row;
}

#include <fstream>
#include <map>
void exhaustive(U lo,U hi,U seed,U modulus,unsigned prime_limit,unsigned cutoff,const std::string& output) {
    if(lo<5 || hi<lo || !modulus || !cutoff || cutoff>200 || prime_limit<3 || prime_limit>300)
        throw std::invalid_argument("invalid bounds");
    W first=W(lo)+(W(seed%modulus)+modulus-lo%modulus)%modulus;
    if(first>hi)throw std::invalid_argument("empty progression");
    U n0=U(first);
    U total=1+(hi-n0)/modulus;
    auto full=offsets(hi-3);
    if(full.size()>=65535)throw std::logic_error("offsets do not fit witness format");
    U left=modulus;
    std::vector<unsigned> small,fixed;
    for(unsigned p=2;p<=1000;++p)if(prime(p)){
        if(left%p==0){
            fixed.push_back(p);while(left%p==0)left/=p;
            small.push_back(p);
        }else if(p<=prime_limit)small.push_back(p);
    }
    if(left!=1)throw std::invalid_argument("unsupported modulus factor");
    std::vector<U> sums;
    std::vector<unsigned> full_index;
    for(unsigned i=0;i<full.size();++i){
        U x=full[i];
        if(std::none_of(fixed.begin(),fixed.end(),[&](U p){return x%p==n0%p;})){
            sums.push_back(x);full_index.push_back(i);
        }
    }
    if(sums.size()>512)throw std::invalid_argument("more than 512 conditioned shifts");
    std::vector<Group> groups;
    for(unsigned p:small)if(modulus%p){
        if(groups.empty() || groups.back().period*p>9000)groups.emplace_back();
        groups.back().period*=p;groups.back().primes.push_back(p);
    }
    for(Group& g:groups)g.build(sums,n0,modulus);
    // If z=p for one of the sieve primes, its own divisibility is valid.
    std::map<U,std::vector<unsigned>> equality;
    for(unsigned i=0;i<full.size();++i)for(unsigned p:small)if(p>2){
        W n=W(full[i])+p;
        if(n>=n0 && n<=hi && (n-n0)%modulus==0)equality[U(n)].push_back(i);
    }
    auto event=equality.begin();
    std::vector<RatioDivisor> extra;
    for(unsigned p=prime_limit+1;p<=307;++p)if(prime(p) && modulus%p){
        U inv=1;for(int j=0;j<6;++j)inv*=2-U(p)*inv;
        extra.push_back({p,inv,UMAX/p});
    }
    std::ofstream out(output,std::ios::binary);
    if(!out)throw std::runtime_error("cannot create witness output");
    std::vector<U> hist(cutoff+1);
    Row active;size_t end=0;
    unsigned best=cutoff;
    for(U k=0,n=n0;k<total;++k){
        while(end<sums.size() && sums[end]<=n-3){active.w[end/64]|=U(1)<<(end%64);++end;}
        Row row=active;
        for(auto& group:groups){
            const auto& mask=group.rows[group.cursor];
            for(size_t j=0;j<row.w.size();++j)row.w[j]&=~mask.w[j];
            if(++group.cursor==group.period)group.cursor=0;
        }
        unsigned hits=0,witness=65535;
        if(event!=equality.end() && event->first==n){
            witness=event->second.front();hits=std::min(cutoff,unsigned(event->second.size()));++event;
        }
        for(size_t j=0;j<row.w.size() && hits<cutoff;++j){
            for(U m=row.w[j];m && hits<cutoff;m&=m-1){
                size_t idx=64*j+std::countr_zero(m);
                U z=n-sums[idx];
                if((z&1)==0)continue;
                bool possible=true;
                for(auto& d:extra)if(z*d.inv<=d.limit && z!=d.p){possible=false;break;}
                if(possible && prime(z)){if(!hits)witness=full_index[idx];++hits;}
            }
        }
        out.put(char(witness&255));out.put(char(witness>>8));
        ++hist[hits];
        if((hits<best || hits<=4) && hits<cutoff){
            best=std::min(best,hits);
            std::cout<<"{\"candidate\":"<<n<<",\"exact_distinct_prime_shifts\":"<<hits<<"}\n"<<std::flush;
        }
        if(k+1<total)n+=modulus;
    }
    out.close();if(!out)throw std::runtime_error("witness output failed");
    std::cout<<"{\"lo\":"<<lo<<",\"hi\":"<<hi<<",\"first_n\":"<<n0<<",\"last_n\":"<<n0+(total-1)*modulus<<",\"modulus\":"<<modulus<<",\"residue\":"<<n0%modulus
             <<",\"every_member_prime_checked\":"<<total<<",\"eligible_distinct_shifts_at_upper_bound\":"<<full.size()<<",\"conditioned_offsets\":"<<sums.size()<<",\"sieve_prime_limit\":"<<prime_limit<<",\"prime_equality_events\":"<<equality.size()<<",\"clamp\":"<<cutoff<<",\"prime_histogram_clamped\":[";
    for(size_t i=0;i<hist.size();++i)std::cout<<(i?",":"")<<hist[i];
    std::cout<<"]}\n";
}
int main(int argc,char** argv){
    try{
        if(argc==3 && std::string(argv[1])=="count"){exact(parse(argv[2]));return 0;}
        if(argc==3 && std::string(argv[1])=="prime"){std::cout<<prime(parse(argv[2]))<<"\n";return 0;}
        if(argc!=9 || std::string(argv[1])!="search")throw std::invalid_argument("usage: search LO HI SEED MODULUS SIEVE_P CUTOFF WITNESS_FILE");
        U a=parse(argv[6]),b=parse(argv[7]);
        if(a>1000 || b>200)throw std::invalid_argument("invalid limits");
        exhaustive(parse(argv[2]),parse(argv[3]),parse(argv[4]),parse(argv[5]),a,b,argv[8]);
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
