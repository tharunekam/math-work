#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using U64=std::uint64_t;
using U128=__uint128_t;


#ifndef FAMILY
#error Define FAMILY=1 for Sadowski or 2 for Andrasek.
#endif
int mod(long long n,int p){int r=n%p;return r<0?r+p:r;}
template<int P>
class Local {
    std::array<std::array<U64,P>,P> masks{};
public:
    Local() {
        std::array<bool,P> sq{};
        for (int z=0;z<P;z++) sq[z*z%P]=true;
        for (int x=0;x<P;x++) {
            std::array<bool,P> permitted{};
            for (int v=0;v<P;v++) {
                const int z=v*v%P;
#if FAMILY==1
                const int b=(z+2)%P, c=mod((z+1)*(1LL*z*z*z+3*z*z+2*z-1),P);
#else
                const int b=mod(z*z-3*z+1,P), c=mod(1LL*z*z*z-7*z*z+13*z-3,P);
#endif
                const int f=(1+x)*(1+b*x)%P*(1+c*x)%P;
                permitted[v]=sq[f];
            }
            for (int w=0;w<P;w++)
                for (int j=0;j<64;j++)
                    masks[x][w]|=U64(permitted[(1+64*w+j)%P])<<j;
        }
    }
    void apply(int x,std::vector<U64>& words) const {
        const auto& pat=masks[x%P];
        for (std::size_t i=0;i<words.size();i++) words[i]&=pat[i%P];
    }
};
template<int... P> struct Sieve;
template<int P,int... Rest> struct Sieve<P,Rest...> : Sieve<Rest...> {
    Local<P> local;
    void apply(int x,std::vector<U64>& words) const {
        local.apply(x,words);
        Sieve<Rest...>::apply(x,words);
    }
};
template<> struct Sieve<> { void apply(int,std::vector<U64>&) const {} };

int main(int argc,char** argv) {
    if (argc!=4) return 1;
    const int lo=std::stoi(argv[1]), hi=std::stoi(argv[2]), V=std::stoi(argv[3]);
    if (lo<1 || hi<lo || hi>300000 || V<1 || V>100000000) return 2;
    static Sieve<64,63,65,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131> sieve;
    U64 tests=0;
    std::vector<U64> words((V+63)/64);
    for (int x=lo;x<=hi;x++) {
        std::fill(words.begin(),words.end(),~U64(0));
        int remainder=V%64;
        if (remainder) words.back()=(U64(1)<<remainder)-1;
        sieve.apply(x,words);
        for (std::size_t j=0;j<words.size();j++) {
            auto val=words[j];
            while (val) {
                unsigned bit=__builtin_ctzll(val);val&=val-1;
                U64 v=64*j+1+bit;
                if(v<3)continue;
                std::cout<<v<<' '<<x<<'\n';
                ++tests;
            }
        }
    }
    std::cerr<<"x="<<lo<<".."<<hi<<" v=1.."<<V<<" pairs="<<U64(hi-lo+1)*V
             <<" modular_survivors="<<tests<<'\n';
}
