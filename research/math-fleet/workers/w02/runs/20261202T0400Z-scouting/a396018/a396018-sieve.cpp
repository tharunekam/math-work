#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cmath>
#include <iostream>
#include <vector>

struct Prime {
    uint32_t p;
    uint64_t inverse;
    uint64_t next;
};

uint64_t inverse_mod_2_64(uint32_t p) {
    uint64_t x=p;
    for(int i=0;i<6;++i) x*=2-uint64_t(p)*x;
    return x;
}

int main(int argc, char** argv) {
    uint64_t limit=argc>1?std::stoull(argv[1]):1000000000ULL;
    uint64_t start=argc>2?std::stoull(argv[2]):1ULL;
    std::vector<Prime> primes;
    std::vector<bool> composite(static_cast<size_t>(std::sqrt(static_cast<long double>(limit+4)))+2,false);
    for(uint32_t i=3;uint64_t(i)*i<=limit+4;i+=2) {
        if(composite[i]) continue;
        primes.push_back({i,inverse_mod_2_64(i),((start+i-1)/i)*i});
        for(uint64_t j=uint64_t(i)*i;j<composite.size();j+=i) composite[j]=true;
    }
    std::array<uint8_t,5> window{};
    constexpr size_t block=1<<17;
    std::vector<uint64_t> residue(block);
    std::vector<uint8_t> w(block);
    uint64_t first[64]={};
    for(uint64_t low=start;low<=limit+4;low+=block) {
        uint64_t high=std::min(limit+5,low+block);
        size_t length=high-low;
        for(size_t i=0;i<length;++i) {
            uint64_t m=low+i;
            residue[i]=m>>__builtin_ctzll(m);
            w[i]=static_cast<uint8_t>((m%2)==0);
        }
        for(auto &r:primes) {
            if(uint64_t(r.p)*r.p>=high) break;
            uint64_t multiple=std::max(r.next,((low+r.p-1)/r.p)*r.p);
            uint64_t threshold=UINT64_MAX/r.p;
            for(;multiple<high;multiple+=r.p) {
                size_t i=multiple-low;
                ++w[i];
                uint64_t z=residue[i]*r.inverse;
                uint64_t next=z*r.inverse;
                while(next<=threshold){z=next;next=z*r.inverse;}
                residue[i]=z;
            }
            r.next=multiple;
        }
        for(size_t i=0;i<length;++i) {
            uint64_t x=low+i;
            window[x%5]=w[i]+(residue[i]>1);
            if(x<start+4) continue;
            uint64_t m=x-4;
            int count=window[0]+window[1]+window[2]+window[3]+window[4]
                -(int(x/2-(m-1)/2)-1)-(int(x/3-(m-1)/3)-1);
            if(!first[count]) {first[count]=m;std::cout<<count<<" "<<m<<"\n"<<std::flush;}
        }
    }
}
