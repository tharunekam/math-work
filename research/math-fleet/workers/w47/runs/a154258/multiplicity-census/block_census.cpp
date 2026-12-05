#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using U = std::uint64_t;
using Digit = std::uint16_t;
struct Bucket { U count=0,first=0,last=0; };
using Histogram = std::map<Digit,Bucket>;

int main(int argc,char** argv) {
    if (argc!=2) throw std::invalid_argument("usage: block_census upper_endpoint");
    const U high=std::stoull(argv[1]);
    if (high<5 || high>1000000000ULL) throw std::invalid_argument("range 5 to 10^9");
    std::vector<std::uint8_t> prime(high/2+1,1);
    prime[0]=0;
    for (U q=3;q<=high/q;q+=2)
        if (prime[q/2])
            for (U j=q*q/2;j<prime.size();j+=q) prime[j]=0;
    std::vector<U> fib={1,2};
    while (fib.back()<high) fib.push_back(fib.back()+fib[fib.size()-2]);
    std::map<U,Digit> shifts;
    for (auto a:fib) for (auto b:fib)
        if ((a%2 || b%2) && a<=high && b<=(high-a)/b) ++shifts[a+b*b];
    constexpr U block=8192;
    for (U e=0;e<=1;++e) {
        const U total=(high-1-e)/2+1;
        std::vector<std::pair<U,Digit>> candidates;
        std::array<U,2> mass{}, sums{};
        std::array<Histogram,2> hist;
        for (const auto& [d,w]:shifts) if (d%2==e) {
            candidates.emplace_back(d/2,w);
            ++mass[0];
            mass[1]+=w;
        }
        if (mass[1]>std::numeric_limits<Digit>::max()) throw std::logic_error("digit overflow");
        for (U begin=0;begin<total;begin+=block) {
            const U end=std::min(total,begin+block);
            std::array<Digit,block> distinct{},extra{};
            for (const auto& [h,w]:candidates) {
                if (h>=end) break;
                const U start=std::max(h,begin);
                const auto* src=prime.data()+(start-h);
                auto* out=distinct.data()+(start-begin);
                for (U j=0;j<end-start;++j) out[j]+=src[j];
                if (w>1) {
                    auto* more=extra.data()+(start-begin);
                    for (U j=0;j<end-start;++j) more[j]+=static_cast<Digit>((w-1)*src[j]);
                }
            }
            for (U i=begin;i<end;++i) {
                const U n=2*i+1+e;
                if (n<5) continue;
                const U base=distinct[i-begin];
                for (U ordered=0;ordered<=1;++ordered) {
                    const Digit count=static_cast<Digit>(base+(ordered?extra[i-begin]:0));
                    auto& b=hist[ordered][count];
                    if (!b.count) b.first=n;
                    ++b.count; b.last=n; sums[ordered]+=count;
                }
            }
        }
        for (U ordered=0;ordered<=1;++ordered) {
            std::cout<<"CENSUS "<<high<<' '<<(1-e)<<' '<<ordered<<' '<<mass[ordered]<<' '<<sums[ordered]<<'\n';
            for (const auto& [k,b]:hist[ordered])
                std::cout<<k<<' '<<b.count<<' '<<b.first<<' '<<b.last<<'\n';
        }
    }
}
