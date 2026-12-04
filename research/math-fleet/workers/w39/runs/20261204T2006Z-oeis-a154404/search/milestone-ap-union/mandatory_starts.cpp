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
// Enumerate every compatible residue choice for each permitted prime subset under
// the product budget. The objective counts the eligible *distinct* original shifts.
#include <set>
#include <fstream>
struct Cost {
    struct Term {unsigned word;U mask;int coefficient;};
    std::vector<Term> terms;
    Cost(const std::vector<U>& full,const std::vector<U>& active,const std::string& filename){
        std::ifstream f(filename);if(!f)throw std::runtime_error("cannot open shift weights");
        std::vector<unsigned> projected;
        U x, q;size_t a=0;
        for(U expected:full){
            if(!(f>>x>>q) || x!=expected || q>255)throw std::invalid_argument("mixed or missing shift weights");
            if(a<active.size() && x==active[a]){projected.push_back(unsigned(q));++a;}
        }
        if(f>>x || a!=active.size())throw std::invalid_argument("extra shift weights");
        for(int sign:{-1,1})for(unsigned bit=0;bit<8;++bit)for(unsigned j=0;j<8;++j){
            U mask=0;
            for(unsigned k=0;k<64 && 64*j+k<projected.size();++k){
                int d=(int(projected[64*j+k])-64)*sign;
                if(d>0 && (unsigned(d)&(1U<<bit)))mask|=U(1)<<k;
            }
            if(mask)terms.push_back({j,mask,sign*int(1U<<bit)});
        }
    }
    unsigned value(const Row& b,unsigned count)const{
        int n=64*int(count);
        for(const auto& c:terms)n+=c.coefficient*std::popcount(b.w[c.word]&c.mask);
        return unsigned(n);
    }
};
Row mandatory;
U feasible_nodes=0;
struct SmallWheel {
    unsigned p;
    std::vector<Row> mask;
};
struct State {
    U r,mod; unsigned score; U normalized;unsigned weighted;
};
struct Compare {
    bool operator()(const State& a,const State& b)const{
        if(a.normalized!=b.normalized)return a.normalized<b.normalized;
        if(a.score!=b.score)return a.score<b.score;
        if(a.mod!=b.mod)return a.mod<b.mod;
        return a.r<b.r;
    }
};
using Leaders=std::set<State,Compare>;
void visit(const std::vector<SmallWheel>& wheels,const Cost& cost,size_t start,const Row& active,
           U r,U mod,U phi,U budget,unsigned top,Leaders& leaders,std::vector<U>& histogram) {
    unsigned score=0;
    for(U w:active.w)score+=std::popcount(w);
    ++histogram[score];
    unsigned weighted=cost.value(active,score);
    State st{r,mod,score,U(W(weighted)*((W(mod)*1000000)/phi)),weighted};
    bool covered=true;
    for(size_t j=0;j<active.w.size();++j)if(active.w[j]&mandatory.w[j]){covered=false;break;}
    feasible_nodes+=covered;
    if(covered && (leaders.size()<top || Compare{}(st,*leaders.rbegin()))){
        leaders.insert(st);
        if(leaders.size()>top)leaders.erase(std::prev(leaders.end()));
    }
    for(size_t i=start;i<wheels.size();++i) {
        const auto& wheel=wheels[i];
        if(mod>budget/wheel.p)break;
        U nr=r;
        for(unsigned k=0;k<wheel.p;++k){
            Row next=active;
            const auto& dead=wheel.mask[nr%wheel.p];
            for(size_t j=0;j<next.w.size();++j)next.w[j]&=~dead.w[j];
            visit(wheels,cost,i+1,next,nr,mod*wheel.p,phi*(wheel.p-1),budget,top,leaders,histogram);
            if(k+1<wheel.p)nr+=mod;
        }
    }
}
int main(int argc,char** argv){
    try{
        if(argc!=9)throw std::invalid_argument("ENDPOINT FIXED_SEED FIXED_MODULUS TOTAL_PRIME_PRODUCT_MAX PRIME_LIMIT TOP SHIFT_WEIGHTS MANDATORY_OFFSETS");
        U end=parse(argv[1]),r=parse(argv[2]),m=parse(argv[3]),budget=parse(argv[4]),limit=parse(argv[5]),top=parse(argv[6]);
        if(end<5 || m<2 || m>budget || budget>10000000000ULL || limit<2 || limit>300 || !top || top>10000)throw std::invalid_argument("invalid parameters");
        r%=m;U rem=m;
        std::vector<unsigned> fixed;
        for(U p=2;p<=1000;++p)if(prime(p) && rem%p==0){fixed.push_back(p);while(rem%p==0)rem/=p;}
        if(rem!=1)throw std::invalid_argument("unsupported core factor");
        std::vector<U> full=offsets(end-3),sums;
        for(U x:full)if(std::none_of(fixed.begin(),fixed.end(),[&](U p){return (x%p)==(r%p);}))sums.push_back(x);
        if(sums.size()>512)throw std::invalid_argument("more than 512 residual shifts");
        std::ifstream mandatory_input(argv[8]);if(!mandatory_input)throw std::runtime_error("cannot open mandatory offsets");
        U mandatory_shift;
        while(mandatory_input>>mandatory_shift){
            if(!std::binary_search(full.begin(),full.end(),mandatory_shift))throw std::invalid_argument("mandatory offset outside eligible set");
            auto iter=std::lower_bound(sums.begin(),sums.end(),mandatory_shift);
            if(iter!=sums.end() && *iter==mandatory_shift){size_t i=iter-sums.begin();mandatory.w[i/64]|=U(1)<<(i%64);}
        }
        if(!mandatory_input.eof())throw std::invalid_argument("invalid mandatory offset file");
        Row active;for(size_t i=0;i<sums.size();++i)active.w[i/64]|=U(1)<<(i%64);
        std::vector<SmallWheel> wheels;
        for(unsigned p=2;p<=limit;++p)if(prime(p) && m%p && p<=budget/m){
            SmallWheel wheel{p,std::vector<Row>(p)};
            for(size_t i=0;i<sums.size();++i)wheel.mask[sums[i]%p].w[i/64]|=U(1)<<(i%64);
            wheels.push_back(std::move(wheel));
        }
        Leaders leaders;
        std::vector<U> hist(sums.size()+1);
        U phi=m;for(unsigned p:fixed)phi=(phi/p)*(p-1);
        Cost cost(full,sums,argv[7]);
        visit(wheels,cost,0,active,r,m,phi,budget,top,leaders,hist);
        U total=0;for(U x:hist)total+=x;
        if(leaders.empty()){std::cout<<"{\"states_exhausted\":"<<total<<",\"feasible_nodes\":0}\n";return 0;}
        std::cout<<"{\"endpoint\":"<<end<<",\"fixed_modulus\":"<<m<<",\"fixed_residue\":"<<r<<",\"product_budget\":"<<budget<<",\"prime_limit\":"<<limit<<",\"full_shifts\":"<<full.size()<<",\"fixed_survivors\":"<<sums.size()<<",\"feasible_nodes\":"<<feasible_nodes<<",\"states_exhausted\":"<<total<<",\"best_normalized_scaled\":"<<leaders.begin()->normalized<<",\"scale\":1000000,\"raw_uncovered_at_best_normalized\":"<<leaders.begin()->score<<",\"leaders\":[";
        bool first=true;
        for(const auto& st:leaders){if(!first)std::cout<<",";first=false;std::cout<<"["<<st.r<<","<<st.mod<<","<<st.score<<"]";}
        std::cout<<"],\"individual_weight_scale\":64,\"weighted_leaders\":[";
        first=true;for(const auto& st:leaders){if(!first)std::cout<<",";first=false;std::cout<<st.weighted;}
        std::cout<<"],\"normalized_leaders_scaled\":[";
        first=true;for(const auto& st:leaders){if(!first)std::cout<<",";first=false;std::cout<<st.normalized;}
        std::cout<<"]}\n";
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
