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

bool prime(U n) {
    if (n < 2) return false;
    for (U p : {2,3,5,7,11,13,17,19,23,29,31,37})
        if (n % p == 0) return n == p;
    const unsigned h = std::countr_zero(n-1);
    const U d = (n-1) >> h;
    // Jim Sinclair's deterministic seven bases for n < 2^64.
    for (U base : {2,325,9375,28178,450775,9780504,1795265022}) {
        const U a = base % n;
        if (!a) continue;
        U x = modpow(a,d,n);
        if (x == 1 || x == n-1) continue;
        bool hit = false;
        for (unsigned j=1; j<h; ++j) {
            x = W(x)*x%n;
            if (x == n-1) {hit=true; break;}
        }
        if (!hit) return false;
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

void exhaustive_sieve(U lo,U hi,U seed,U modulus,unsigned first_prime,unsigned second_prime,
                      unsigned first_keep,unsigned last_keep,unsigned cutoff) {
    if(lo<5 || hi<lo || modulus==0 || !first_keep || !last_keep || last_keep>first_keep || !cutoff)
        throw std::invalid_argument("invalid bounds");
    W first=W(lo)+(W(seed%modulus)+modulus-lo%modulus)%modulus;
    if(first>hi) throw std::invalid_argument("empty progression");
    const U n0=U(first);
    const U total=1+(hi-n0)/modulus;
    const auto full=offsets(hi-3);
    std::vector<unsigned> fixed;
    U mod_left=modulus;
    for(unsigned p=2;p<=1000 && mod_left!=1;++p)if(prime(p) && mod_left%p==0) {
        fixed.push_back(p);while(mod_left%p==0)mod_left/=p;
    }
    if(mod_left!=1)throw std::invalid_argument("modulus factor exceeds the supported wheel");
    std::vector<U> sums;
    for(U x:full)if(std::none_of(fixed.begin(),fixed.end(),[&](U p){return x%p==n0%p;}))sums.push_back(x);
    if(sums.size()>512)throw std::invalid_argument("more than 512 conditioned shifts");
    std::vector<Group> groups;
    for(unsigned p=2;p<=first_prime;++p)if(prime(p) && modulus%p) {
        if(groups.empty() || groups.back().period*p>9000)groups.emplace_back();
        groups.back().period*=p;groups.back().primes.push_back(p);
    }
    for(Group& g:groups)g.build(sums,n0,modulus);
    std::cerr<<"total "<<total<<" conditioned actual shifts "<<sums.size()<<" of "<<full.size()
             <<" groups "<<groups.size()<<", first_n "<<n0<<"\n";
    Row active;
    size_t end=0;
    std::vector<U> score_hist(sums.size()+1);
    std::vector<Entry> shortlisted;
    shortlisted.reserve(3ULL*first_keep);
    unsigned largest=unsigned(sums.size());
    for(U k=0,n=n0;k<total;++k){
        while(end<sums.size() && sums[end]<=n-3){
            active.w[end/64]|=U(1)<<(end%64);
            ++end;
        }
        Row row=active;
        for(auto& group:groups){
            const auto& mask=group.rows[group.cursor];
            for(size_t j=0;j<row.w.size();++j)row.w[j]&=~mask.w[j];
            if(++group.cursor==group.period)group.cursor=0;
        }
        unsigned score=0;for(U w:row.w)score+=std::popcount(w);
        ++score_hist[score];
        if(score<=largest) {
            shortlisted.push_back({n,score});
            if(shortlisted.size()==3ULL*first_keep){
                std::nth_element(shortlisted.begin(),shortlisted.begin()+first_keep,shortlisted.end(),better<Entry>);
                largest=shortlisted[first_keep].score;
                shortlisted.resize(first_keep);
            }
        }
        if(k+1<total)n+=modulus;
    }
    keep(shortlisted,first_keep);
    std::vector<RatioDivisor> late;
    for(unsigned p=first_prime+1;p<=second_prime;++p)if(prime(p) && modulus%p){
        U inv=1;for(int j=0;j<6;++j)inv*=2-U(p)*inv;
        if(inv*p!=1)throw std::logic_error("bad inverse");
        late.push_back({p,inv,UMAX/p});
    }
    const unsigned first_best=shortlisted.front().score, first_worst=shortlisted.back().score;
    std::cerr<<"first sieve "<<shortlisted.size()<<" scores "<<first_best<<".."<<first_worst<<"\n";
    for(auto& a:shortlisted) {
        const U k=(a.n-n0)/modulus;
        Row row=filtered(groups,k,active);
        unsigned score=0;
        for(size_t j=0;j<row.w.size();++j)for(U m=row.w[j];m;m&=m-1){
            const auto idx=64*j+std::countr_zero(m);
            const U x=sums[idx];
            if(x>a.n-3)break;
            U z=a.n-x;
            bool ok=true;
            for(const auto& d:late)if(z*d.inv<=d.limit && z!=d.p){ok=false;break;}
            score+=ok;
        }
        a.score=score;
    }
    keep(shortlisted,last_keep);
    std::cerr<<"second sieve "<<shortlisted.size()<<" scores "<<shortlisted.front().score<<".."<<shortlisted.back().score<<"\n";
    std::vector<U> hist(cutoff+1);
    unsigned best=cutoff;
    for(const auto& a:shortlisted) {
        const auto ps=paid_primes(a.n,full,cutoff);
        const unsigned count=unsigned(ps.size());
        ++hist[count];
        if((count<best || count<=4) && count<cutoff){
            best=std::min(best,count);
            std::cout<<"{\"candidate\":"<<a.n<<",\"exact_distinct_prime_shifts\":"<<count<<",\"screen\":"<<a.score<<"}\n"<<std::flush;
        }
        if(count==0){exact(a.n);return;}
    }
    std::cout<<"{\"lo\":"<<lo<<",\"hi\":"<<hi<<",\"first_n\":"<<n0<<",\"last_n\":"<<n0+(total-1)*modulus<<",\"modulus\":"<<modulus<<",\"residue\":"<<n0%modulus<<",\"every_progression_member_ranked\":"<<total<<",\"first_prime_limit\":"<<first_prime<<",\"second_prime_limit\":"<<second_prime<<",\"second_stage_n\":"<<std::min<U>(total,first_keep)<<",\"exact_shortlist_n\":"<<shortlisted.size()<<",\"first_minimum\":"<<first_best<<",\"first_cutoff\":"<<first_worst<<",\"second_minimum\":"<<shortlisted.front().score<<",\"last_score\":"<<shortlisted.back().score<<",\"clamp\":"<<cutoff<<",\"prime_histogram_clamped\":[";
    for(size_t i=0;i<hist.size();++i)std::cout<<(i?",":"")<<hist[i];
    std::cout<<"],\"first_sieve_score_histogram\":[";
    for(size_t i=0;i<score_hist.size();++i)std::cout<<(i?",":"")<<score_hist[i];
    std::cout<<"]}\n";
}
int main(int argc,char** argv){
    try{
        if(argc==3 && std::string(argv[1])=="count"){exact(parse(argv[2]));return 0;}
        if(argc==3 && std::string(argv[1])=="prime"){std::cout<<prime(parse(argv[2]))<<"\n";return 0;}
        if(argc!=11 || std::string(argv[1])!="search")throw std::invalid_argument("usage: search LO HI SEED MODULUS FIRST_P SECOND_P FIRST_KEEP LAST_KEEP CUTOFF");
        U a=parse(argv[6]),b=parse(argv[7]),c=parse(argv[8]),d=parse(argv[9]),e=parse(argv[10]);
        if(a<3 || a>1000 || b<a || b>30000 || c>10000000 || d>c || e>100000)throw std::invalid_argument("invalid sieve dimensions");
        exhaustive_sieve(parse(argv[2]),parse(argv[3]),parse(argv[4]),parse(argv[5]),a,b,c,d,e);
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
