#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;

static constexpr std::array<u64, 10> wheel = {3,5,7,11,13,17,19,23,29,31};
static constexpr std::array<u64, 7> bases = {2,325,9375,28178,450775,9780504,1795265022};

struct Montgomery {
    u64 n, inv, one, r2;
    explicit Montgomery(u64 modulus) : n(modulus), inv(1) {
        for (int i=0;i<6;++i) inv *= 2-n*inv;
        inv = -inv;
        one = (u128(1) << 64) % n;
        r2 = u128(one)*one%n;
    }
    u64 mul(u64 x,u64 y) const {
        const u128 t = u128(x)*y;
        const u64 correction = u64(t)*inv;
        const u64 reduced = (t+u128(correction)*n)>>64;
        return reduced>=n ? reduced-n : reduced;
    }
    u64 power(u64 a,u64 d) const {
        u64 x=mul(a%n,r2), y=one;
        for(;d;d>>=1) {
            if(d&1) y=mul(y,x);
            x=mul(x,x);
        }
        return y;
    }
};

bool prime(u64 n) {
    if(n<2 || n%2==0) return n==2;
    for(const u64 p : {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,
                       71,73,79,83,89,97,101,103,107,109,113,127,131}) {
        if(n%p==0) return n==p;
    }
    // The seven deterministic Miller--Rabin bases cover all uint64 inputs.
    // Montgomery addition here requires the tighter bound n < 2^63.
    const int k=__builtin_ctzll(n-1);
    const Montgomery mod(n);
    for(u64 base:bases) {
        if(base%n==0) continue;
        u64 x=mod.power(base,(n-1)>>k);
        if(x==mod.one || x==n-mod.one) continue;
        bool hit=false;
        for(int j=1;j<k;++j) {
            x=mod.mul(x,x);
            if(x==n-mod.one){hit=true;break;}
        }
        if(!hit) return false;
    }
    return true;
}

int main(int argc,char** argv) {
    if(argc<5) return 2;
    const u64 lower=std::stoull(argv[1]), upper=std::stoull(argv[2]), M=std::stoull(argv[3]);
    if(upper >= (u64(1)<<63) || upper<5 || lower>upper) return 2;
    u64 prod=2;
    for(const u64 p:wheel)prod*=p;
    if(M!=prod) return 2;
    std::vector<u64> fib={1,2};
    while(fib[fib.size()-1]<=upper) {
        fib.push_back(fib.back()+fib[fib.size()-2]);
    }
    std::set<u64> distinct;
    for(auto s:fib) for(auto t:fib) {
        const u128 shift=u128(s)+u128(t)*t;
        if(shift<=upper-3 && (u64(shift)&1)) distinct.insert(u64(shift));
    }
    std::set<u64> classes;
    unsigned best=std::numeric_limits<unsigned>::max();
    u64 tested=0, best_n=0;
    for(int id=4;id<argc;++id) {
        const u64 r=std::stoull(argv[id]);
        if(r>=M || r%2 || !classes.insert(r).second) return 2;
        std::vector<u64> possible;
        for(auto shift:distinct)
            if(std::gcd((r+M-shift%M)%M,M)==1) possible.push_back(shift);
        for(u64 n=r+((lower>r?(lower-r+M-1)/M:0)*M); n<=upper; n+=M) {
            ++tested;
            unsigned count=0;
            for(u64 p:wheel) if(n>=p&&distinct.count(n-p)) ++count;
            for(u64 shift:possible) {
                if(shift>n-3 || count>=best) break;
                if(prime(n-shift)) ++count;
            }
            if(count<best) {
                best=count;best_n=n;
                std::cout<<"minimum "<<count<<" input "<<n<<" inspected "<<tested<<'\n'<<std::flush;
                if(count==0)return 1;
            }
        }
    }
    std::cout<<"summary "<<lower<<" "<<upper<<" "<<classes.size()<<" "<<tested<<" "<<best<<" "<<best_n<<'\n';
}
