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

void search(U lo,U hi,unsigned width,unsigned shortlist,unsigned pmax,unsigned cutoff) {
    if (lo<5 || hi<lo || !width || !shortlist || !cutoff || pmax<41 || pmax>4000) throw std::invalid_argument("invalid search bounds");
    const auto sums=offsets(hi-3);
    const size_t words=(sums.size()+63)/64;
    Bits init(words,UMAX);
    if(sums.size()%64) init.back()=(U(1)<<(sums.size()%64))-1;
    std::vector<Node> beam={{0,unsigned(sums.size()),init}};
    U M=1;
    for(unsigned p:{2,3,5,7,11,13,17,19,23,29,31,37}){
        Wheel w(p,sums);
        if(W(M)*p>UMAX)throw std::overflow_error("CRT overflow");
        std::vector<Child> kids;
        kids.reserve(size_t(p)*beam.size());
        for(unsigned i=0;i<beam.size();++i){
            auto& a=beam[i];
            for(unsigned k=0;k<p;++k){
                U r=a.r+M*k; const U* mask=w.killed(r);
                unsigned killed=0;
                for(size_t j=0;j<words;++j) killed+=std::popcount(a.live[j]&mask[j]);
                kids.push_back({r,a.score-killed,i});
            }
        }
        keep(kids,width);
        std::vector<Node> next;next.reserve(kids.size());
        for(const auto& c:kids){
            Bits b=beam[c.parent].live;const U* mask=w.killed(c.n);
            for(size_t j=0;j<words;++j)b[j]&=~mask[j];
            next.push_back({c.n,c.score,std::move(b)});
        }
        beam=std::move(next); M*=p;
        std::cerr<<"CRT "<<p<<" modulus "<<M<<" nodes "<<beam.size()<<" remaining "<<beam.front().score<<".."<<beam.back().score<<"\n";
    }
    std::vector<Wheel> remainder;
    for(unsigned p=41;p<=pmax;++p)if(prime(p))remainder.emplace_back(p,sums);
    U candidates=0;
    std::vector<Entry> top; top.reserve(shortlist*3ULL);
    Bits live(words);
    for(const auto& node:beam){
        W start=node.r;
        if(start<lo)start+=((W(lo)-start+M-1)/M)*M;
        for(W n=start;n<=hi;n+=M){
            ++candidates;
            live=node.live;
            for(const auto& w:remainder){
                const U* mask=w.killed(U(n));
                for(size_t j=0;j<words;++j)live[j]&=~mask[j];
            }
            // This exact mask respects shifts appearing inside the search window.
            const size_t end=std::upper_bound(sums.begin(),sums.end(),U(n)-3)-sums.begin();
            unsigned surviving=0;
            for(size_t j=0;j<end/64;++j)surviving+=std::popcount(live[j]);
            if(end%64)surviving+=std::popcount(live[end/64]&((U(1)<<(end%64))-1));
            top.push_back({U(n),surviving});
            if(top.size()==3ULL*shortlist)keep(top,shortlist);
        }
    }
    keep(top,shortlist);
    if(top.empty())throw std::runtime_error("empty candidate list");
    unsigned best=UINT32_MAX;
    std::vector<unsigned> hist(cutoff+1);
    for(const auto& e:top){
        const auto ps=paid_primes(e.n,sums,cutoff);
        hist[ps.size()]++;
        if(ps.size()<best && ps.size()<cutoff){
            best=ps.size();
            std::cout<<"{\"improvement\":true,\"n\":"<<e.n<<",\"screen\":"<<e.score<<",\"exact_count\":"<<best<<"}\n"<<std::flush;
        }
        if(ps.empty()){exact(e.n);return;}
    }
    std::cout<<"{\"lo\":"<<lo<<",\"hi\":"<<hi<<",\"beam\":"<<width<<",\"prime_limit\":"<<pmax<<",\"maximum_offsets\":"<<sums.size()
      <<",\"ranked_crt_integers\":"<<candidates<<",\"tested_for_primes\":"<<top.size()
      <<",\"minimum_screen\":"<<top.front().score<<",\"maximum_shortlist_screen\":"<<top.back().score
      <<",\"histogram_clamped_at\":"<<cutoff<<",\"histogram\":[";
    for(size_t i=0;i<hist.size();++i)std::cout<<(i?",":"")<<hist[i];
    std::cout<<"]}\n";
}

int main(int argc,char** argv){
    try{
        if(argc==3 && std::string(argv[1])=="count"){exact(parse(argv[2]));return 0;}
        if(argc==3 && std::string(argv[1])=="prime"){std::cout<<prime(parse(argv[2]))<<"\n";return 0;}
        if(argc!=8 || std::string(argv[1])!="search")throw std::invalid_argument("usage: count N | prime N | search LO HI BEAM SHORTLIST PMAX CUTOFF");
        const U b=parse(argv[4]),s=parse(argv[5]),p=parse(argv[6]),c=parse(argv[7]);
        if(b>1000000 || s>10000000 || p>4000 || c>100000)throw std::invalid_argument("requested search size is excessive");
        search(parse(argv[2]),parse(argv[3]),b,s,p,c);
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
