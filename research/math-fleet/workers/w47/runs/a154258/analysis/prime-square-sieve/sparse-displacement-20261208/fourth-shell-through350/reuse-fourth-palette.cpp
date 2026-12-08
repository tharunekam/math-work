#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer=mpz_class;
struct Entry { uint64_t value; uint32_t s,t; };
struct Prime { Integer value,displacement; uint64_t key; };
uint64_t low(const Integer& value) {
    Integer reduced;mpz_fdiv_r_2exp(reduced.get_mpz_t(),value.get_mpz_t(),64);
    uint64_t result=0;std::size_t count=0;
    mpz_export(&result,&count,-1,sizeof(result),0,0,reduced.get_mpz_t());
    return result;
}
int main(int argc,char**argv) {
    if(argc!=5)return 1;
    Integer m(argv[1]),sq=m*m;
    std::vector<Integer> f{0,1};
    while(f.back()<=sq+2*m)f.push_back(f.back()+f[f.size()-2]);
    std::vector<uint64_t> fl;
    for(const auto& v:f)fl.push_back(low(v));
    std::vector<Entry> lookup;
    for(uint32_t t=2;f.at(t)*f.at(t)+1<=sq+2*m-3;++t){
        Integer cap=sq+2*m-3-f[t]*f[t];
        for(uint32_t s=2;f.at(s)<=cap;++s){
            if(!(fl[s]&1)&&!(fl[t]&1))continue;
            lookup.push_back({fl[s]+fl[t]*fl[t],s,t});
        }
    }
    std::sort(lookup.begin(),lookup.end(),[](auto a,auto b){
        if(a.value!=b.value)return a.value<b.value;
        if(a.s!=b.s)return a.s<b.s;
        return a.t<b.t;
    });
    constexpr unsigned bits=19;
    std::vector<uint32_t> starts((1<<bits)+1);std::size_t index=0;
    for(unsigned bin=0;bin<(1<<bits);++bin){
        starts[bin]=index;
        while(index<lookup.size()&&(lookup[index].value>>(64-bits))==bin)++index;
    }
    starts.back()=index;
    std::ifstream palette(argv[2]),input(argv[3]); std::ofstream out(argv[4]);
    if(!palette||!input||!out)return 2;
    std::vector<Prime> items;Integer value;
    while(palette>>value){
        if(value<=2||value==sq||mpz_even_p(value.get_mpz_t()))return 3;
        Integer d=sq-value;items.push_back({value,d,low(d)});
    }
    uint64_t count=0,covered=0,hits=0,probes=0;
    int i,j;
    while(input>>i>>j){
        Integer u=f.at(i)+f.at(j)*f.at(j);uint64_t base=low(u);
        if(u>2*m||(!(fl[i]&1)&&!(fl[j]&1)))return 4;
        bool found=false;
        for(std::size_t k=0;k<items.size();++k){
            const auto& item=items[k];
            uint64_t key=base+item.key;const auto bin=key>>(64-bits);
            for(uint32_t n=starts[bin];n<starts[bin+1];++n){
                const auto e=lookup[n];
                if(e.value!=key)continue;
                ++probes;
                if(f[e.s]+f[e.t]*f[e.t]!=u+item.displacement)continue;
                if(item.value+f[e.s]+f[e.t]*f[e.t]!=sq+u)return 5;
                out<<count<<' '<<i<<' '<<j<<' '<<k<<' '<<e.s<<' '<<e.t<<'\n';
                ++hits;found=true;
                break;
            }
        }
        covered+=found;++count;
    }
    std::cout<<"remaining "<<count<<" palette "<<items.size()<<" separated_fingerprint_entries "<<lookup.size()
        <<" queries "<<count*items.size()<<" exact_reconstructions "<<probes<<" prime_offset_hits "<<hits<<" covered "<<covered<<'\n';
}
