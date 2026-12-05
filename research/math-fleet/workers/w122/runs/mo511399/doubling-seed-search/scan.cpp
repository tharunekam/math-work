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
                const int b=(4*v+4)%P, t=(4*v+3)%P;
                const int f=(1+x)*(1+b*x)%P*(1+(t*t%P)*x)%P;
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

bool is_square(U128 n,U64& y) {
    y=static_cast<U64>(std::sqrt(static_cast<long double>(n)));
    while (U128(y)*y>n) --y;
    while (U128(y+1)*(y+1)<=n) ++y;
    return U128(y)*y==n;
}
int main(int argc,char** argv) {
    if (argc!=4) return 1;
    const int lo=std::stoi(argv[1]), hi=std::stoi(argv[2]), V=std::stoi(argv[3]);
    if (lo<1 || hi<lo || hi>65536 || V<1 || V>1249999) return 2;
    static Sieve<64,63,65,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73> sieve;
    U64 tests=0,known=0,hits=0;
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
                if (v==U64(x) || 4*v+1==U64(x)) {++known;continue;}
                ++tests;
                U64 b=4*v+4,t=b-1;
                U128 n=U128(1+x)*(1+b*x)*(1+U128(t)*t*x);
                U64 y;
                if (is_square(n,y)) {
                    std::cout<<v<<' '<<x<<' '<<y<<'\n';++hits;
                }
            }
        }
    }
    std::cerr<<"x="<<lo<<".."<<hi<<" v=1.."<<V<<" pairs="<<U64(hi-lo+1)*V
             <<" universal="<<known<<" exact="<<tests<<" additional="<<hits<<'\n';
}
