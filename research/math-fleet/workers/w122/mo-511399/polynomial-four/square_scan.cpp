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
    void apply(U64 x,std::vector<U64>& words) const {
        const auto& pat=masks[x%P];
        for (std::size_t i=0;i<words.size();i++) words[i]&=pat[i%P];
    }
};
template<int... P> struct Sieve;
template<int P,int... Rest> struct Sieve<P,Rest...> : Sieve<Rest...> {
    Local<P> local;
    void apply(U64 x,std::vector<U64>& words) const {
        local.apply(x,words);
        Sieve<Rest...>::apply(x,words);
    }
};
template<> struct Sieve<> { void apply(U64,std::vector<U64>&) const {} };

int main(int argc,char**argv){
    if(argc!=2)return 2;
    U64 M=std::stoull(argv[1]);
    if(M<2 || M>3000000)return 2;
    static Sieve<64,63,65,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131> sieve;
    U64 cells=0,pairs=0;
    std::vector<U64> words;
    for(U64 m=2;m<=M;++m){
        U64 x=m*m-1;
        U64 bound=(FAMILY==1?2:3)*x-1;
        U64 largest=U64(std::sqrt(static_cast<long double>(bound)));
        while((largest+1)*(largest+1)<=bound)++largest;
        while(largest*largest>bound)--largest;
        if(largest<3)continue;
        pairs+=largest-2;
        words.assign((largest+63)/64,~U64(0));
        if(largest%64)words.back()=(U64(1)<<(largest%64))-1;
        sieve.apply(x,words);
        for(std::size_t j=0;j<words.size();++j){
            U64 mask=words[j];
            while(mask){
                unsigned bit=__builtin_ctzll(mask);
                mask&=mask-1;
                U64 k=64*j+1+bit;
                if(k>=3){std::cout<<k<<' '<<x<<'\n';++cells;}
            }
        }
    }
    std::cerr<<"maximum_root "<<M<<" pairs "<<pairs<<" modular_survivors "<<cells<<'\n';
}
