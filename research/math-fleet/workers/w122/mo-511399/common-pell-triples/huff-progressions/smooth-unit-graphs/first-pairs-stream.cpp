#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using UInt = std::uint64_t;
using Wide = __uint128_t;
constexpr std::array<UInt,16> primes={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};

Wide gcdWide(Wide a,Wide b) {
    while(b) {
        Wide remainder=a%b;
        a=b;
        b=remainder;
    }
    return a;
}
std::string decimal(Wide value) {
    std::string result;
    do {
        result.push_back(char('0'+value%10));
        value/=10;
    } while(value);
    std::reverse(result.begin(),result.end());
    return result;
}

int main(int argc,char**argv) {
    if(argc!=4) return 2;
    int primeCount=std::stoi(argv[1]);
    if(primeCount<1 || primeCount>int(primes.size())) return 3;
    std::ifstream input(argv[2]);
    std::ofstream output(argv[3]);
    if(!input || !output) return 4;
    UInt abcCount=0,divisors=0,heights=0;
    auto enumerateOrigin=[&](UInt numerator,UInt denominator) {
        if(numerator<=denominator || numerator-denominator<=denominator) return;
        std::vector<std::pair<UInt,int>> factors;
        UInt first=numerator,second=numerator-denominator;
        for(int i=0;i<primeCount;++i) {
            int exponent=0;
            while(first%primes[i]==0) {
                first/=primes[i];
                ++exponent;
            }
            while(second%primes[i]==0) {
                second/=primes[i];
                ++exponent;
            }
            if(exponent) factors.emplace_back(primes[i],exponent);
        }
        if(first!=1 || second!=1) throw std::runtime_error("Outside prime support");
        UInt upper=numerator-2*denominator;
        auto recurse=[&](auto&& self,std::size_t index,UInt divisor)->void {
            if(index<factors.size()) {
                auto [prime,exponent]=factors[index];
                for(int j=0;j<=exponent;++j) {
                    self(self,index+1,divisor);
                    if(divisor>upper/prime) break;
                    divisor*=prime;
                }
                return;
            }
            ++divisors;
            if(divisor%denominator!=numerator%denominator) return;
            UInt u=(numerator-divisor)/denominator;
            if(u<2) return;
            Wide product=Wide(u)*(numerator-denominator);
            if(product%divisor) return;
            Wide v=product/divisor;
            if(v<=u) throw std::runtime_error("Incorrect factor order");
            Wide h=gcdWide(u-1,v-1);
            Wide a=(u-1)/h,b=(v-1)/h;
            output<<decimal(a)<<' '<<decimal(b)<<' '<<decimal(h)<<'\n';
            ++heights;
        };
        recurse(recurse,0,1);
    };
    UInt a,b;
    while(input>>a>>b) {
        if(!a || a>b || std::gcd(a,b)!=1) throw std::runtime_error("Nonprimitive source");
        if(a>std::numeric_limits<UInt>::max()-b) throw std::runtime_error("Source too large");
        ++abcCount;
        enumerateOrigin(a+b,b);
        if(a!=b) enumerateOrigin(a+b,a);
    }
    if(!input.eof()) throw std::runtime_error("Invalid source integer");
    std::cerr<<"n="<<primeCount<<" abc="<<abcCount<<" bounded_divisors="<<divisors
             <<" primitive_pairs="<<heights<<"\n";
}
