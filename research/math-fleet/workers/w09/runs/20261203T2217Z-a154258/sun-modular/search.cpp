#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using U=uint64_t;
using W=__uint128_t;
constexpr unsigned WORDS=6;
using Mask=std::array<U,WORDS>;
struct Prime {
    unsigned p, phase, step;
    std::vector<Mask> allowed;
};
U mulmod(U a,U b,U n) {return W(a)*b%n;}
U powmod(U a,U d,U n){
    U u=1;
    while(d){
        if(d&1)u=mulmod(u,a,n);
        a=mulmod(a,a,n);d>>=1;
    }
    return u;
}
bool primality(U n){
    if(n<2)return false;
    if(!(n&1))return n==2;
    const unsigned s=__builtin_ctzll(n-1);
    const U d=(n-1)>>s;
    auto mr=[&](U a){
        a%=n;if(!a)return true;
        U x=powmod(a,d,n);if(x==1||x==n-1)return true;
        for(unsigned i=1;i<s;++i){x=mulmod(x,x,n);if(x==n-1)return true;}
        return false;
    };
    // Proven deterministic ranges, including all unsigned 64-bit inputs.
    if(n<4759123141ULL)return mr(2)&&mr(7)&&mr(61);
    if(n<1122004669633ULL)return mr(2)&&mr(13)&&mr(23)&&mr(1662803);
    for(U a:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL})if(!mr(a))return false;
    return true;
}
int main(int argc,char**argv) {
    if(argc!=5 && argc!=6)return 2;
    std::ofstream rare; if(argc==6)rare.open(argv[5]);
    std::ifstream file(argv[1]); U mod,classes;
    file>>mod>>classes;
    U lo=std::stoull(argv[2]),hi=std::stoull(argv[3]);
    unsigned cap=std::stoul(argv[4]);
    unsigned best=cap+1;U best_n=0,visits=0,candidates=0;
    std::vector<U> hist(cap+1,0);
    for(U ci=0;ci<classes;++ci){
        U rem;unsigned count;file>>rem>>count;
        std::vector<U> shifts(count);
        for(auto &x:shifts)file>>x;
        assert(file&&count<=WORDS*64);
        U first=rem+((lo>rem?(lo-rem+mod-1)/mod:0)*mod);
        if (first>hi)continue;
        Mask initial{};for(unsigned i=0;i<count;++i)initial[i/64]|=U(1)<<(i%64);
        std::vector<Prime> primes;
        for(unsigned p=3;p<=251;p+=2){
            if(mod%p==0||!primality(p))continue;
            Prime row{p,unsigned(first%p),unsigned(mod%p),std::vector<Mask>(p,initial)};
            for(unsigned i=0;i<count;++i)row.allowed[shifts[i]%p][i/64]&=~(U(1)<<(i%64));
            primes.push_back(std::move(row));
        }
        const unsigned words=(count+63)/64;
        for(U n=first;n<=hi;n+=mod){
            ++visits; Mask m=initial;
            for(auto &q:primes){
                const Mask &good=q.allowed[q.phase];for(unsigned j=0;j<words;++j)m[j]&=good[j];
                q.phase+=q.step;if(q.phase>=q.p)q.phase-=q.p;
            }
            unsigned hits=0;
            for(unsigned w=0;w<words&&hits<cap;++w){
                U b=m[w];
                while(b&&hits<cap){
                    const unsigned i=64*w+__builtin_ctzll(b); b&=b-1;
                    if(primality(n-shifts[i]))++hits;
                }
            }
            ++hist[hits];
            if(rare.is_open() && hits<cap)rare<<n<<' '<<hits<<'\n';
            if(hits<best){best=hits;best_n=n;}
            if(!hits){++candidates;std::cout<<"RECHECK "<<n<<'\n'<<std::flush;}
        }
    }
    std::cout<<"{\"checked\":"<<visits<<",\"cap\":"<<cap<<",\"hist\":[";
    for(unsigned i=0;i<=cap;++i)std::cout<<(i?",":"")<<hist[i];
    std::cout<<"],\"minimum_screen_hits\":"<<best<<",\"min_n\":"<<best_n
             <<",\"zero_screen_hits\":"<<candidates<<"}\n";
}
