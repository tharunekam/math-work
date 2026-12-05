// Check all integer Pell indices in a regular congruence class, at every tested height.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U = std::uint64_t;
struct Mask { unsigned p; std::vector<U> table; };
int main(int argc,char** argv) {
    if(argc<9)return 2;
    const unsigned n=std::stoul(argv[1]), a=std::stoul(argv[2]), b=std::stoul(argv[3]), period=std::stoul(argv[4]);
    const unsigned M=std::stoul(argv[5]), prime_limit=std::stoul(argv[6]), height=std::stoul(argv[7]), d=n*n-1;
    if(M%period)throw std::invalid_argument("period must divide M");
    std::vector<unsigned> cls;
    for(int i=8;i<argc;i++)cls.push_back(std::stoul(argv[i]));
    std::vector<unsigned> reps;
    for(unsigned k=0;k<=M/2;k++)if(std::find(cls.begin(),cls.end(),k%period)!=cls.end())reps.push_back(k);
    for(unsigned k:cls)if(std::find(cls.begin(),cls.end(),(period-k)%period)==cls.end())throw std::invalid_argument("symmetry");
    const unsigned blocks=(reps.size()+63)/64;
    std::vector<bool> primes(prime_limit+1,true);primes[0]=primes[1]=false;
    for(unsigned j=2;j*j<=prime_limit;j++)if(primes[j])for(unsigned k=j*j;k<=prime_limit;k+=j)primes[k]=false;
    std::vector<Mask> sets;
    for(unsigned p=3;p<=prime_limit;p++)if(primes[p]) {
        auto mul=[=](U x,U y){return (x*y)%p;};
        auto power=[&](unsigned m){U x=1,y=0,z=n%p,w=1;while(m){if(m&1){U u=(mul(x,z)+mul(d,mul(y,w)))%p;y=(mul(x,w)+mul(y,z))%p;x=u;}U u=(mul(z,z)+mul(d,mul(w,w)))%p;w=2*mul(z,w)%p;z=u;m/=2;}return std::pair<U,U>{x,y};};
        auto [V,C]=power(M);
        if(C||mul(V,V)!=1)continue;
        std::vector<unsigned> cr(reps.size());
        for(unsigned r=0;r<reps.size();r++){auto [v,c]=power(reps[r]);cr[r]=mul(c,c);}
        std::vector<bool> sq(p,false);for(unsigned i=0;i<p;i++)sq[mul(i,i)]=true;
        sets.push_back({p,std::vector<U>(p*blocks)});
        auto& bits=sets.back().table;
        for(unsigned x=0;x<p;x++) {
            U t=mul((1+mul(a,x))%p,(1+mul(b,x))%p);
            for(unsigned r=0;r<reps.size();r++)if(sq[mul(t,(1+mul(cr[r],x))%p)])bits[x*blocks+r/64]|=U(1)<<(r%64);
        }
    }
    std::vector<U> mask(blocks);
    unsigned possible=0;
    for(unsigned x=1;x<=height;x++) {
        std::fill(mask.begin(),mask.end(),~U(0)); if(reps.size()%64)mask.back()=(U(1)<<(reps.size()%64))-1;
        for(const auto& s:sets){const U* row=&s.table[(x%s.p)*blocks];U any=0;
            for(unsigned i=0;i<blocks;i++){mask[i]&=row[i];any|=mask[i];}if(!any)break;}
        unsigned hit=0;
        for(U v:mask)hit+=std::popcount(v);
        if(x==d && hit!=reps.size())throw std::runtime_error("known doubled mark lost");
        if(hit){possible++;std::cout<<x<<" "<<hit<<"\n";}
    }
    std::cerr<<"index_period "<<M<<" reflected_classes "<<reps.size()<<" prime_count "<<sets.size()<<" possible_heights "<<possible<<"\n";
    for(const auto& s:sets)std::cerr<<s.p<<" ";std::cerr<<"\n";
}
