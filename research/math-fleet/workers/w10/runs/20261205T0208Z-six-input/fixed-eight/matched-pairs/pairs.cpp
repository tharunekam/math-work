// All squareclass coincidences for x*(x+1)*(8*x+1) in a finite interval.
// Each entry stores an unsigned 128-bit kernel split into sorted limbs.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U=std::uint64_t;
using W=unsigned __int128;
struct Entry{
    U lo;
    std::uint32_t hi,x;
    bool operator<(const Entry& b)const{return hi<b.hi || (hi==b.hi && (lo<b.lo || (lo==b.lo && x<b.x)));}
    bool same(const Entry& b)const{return hi==b.hi && lo==b.lo;}
};
int main(int argc,char**argv){
    if(argc!=2) return 2;
    const unsigned N=std::stoul(argv[1]);
    if(!N || N>10000000)return 2;
    const unsigned M=8*N+1;
    std::vector<unsigned> ker(M+1);
    for(unsigned i=0;i<=M;i++)ker[i]=i;
    for(U p=2;p*p<=M;p++){
        bool prime=true;for(U q=2;q*q<=p;q++)if(p%q==0){prime=false;break;}
        if(!prime)continue;
        U square=p*p;
        for(U q=square;q<=M;){
            for(U j=q;j<=M;j+=q)ker[j]/=square;
            if(q>M/square)break;
            q*=square;
        }
    }
    std::vector<Entry> all;all.reserve(N);
    for(unsigned x=1;x<=N;x++){
        W k=W(ker[x])*ker[x+1]*ker[8*x+1];
        // x coprime with both factors. The remaining pair has gcd 1 or 7.
        if(ker[x+1]%7==0 && ker[8*x+1]%7==0)k/=49;
        all.push_back({U(k),std::uint32_t(k>>64),x});
    }
    std::sort(all.begin(),all.end());
    for(std::size_t i=0;i<all.size();){
        std::size_t end=i+1;while(end<all.size() && all[end].same(all[i])) ++end;
        if(end-i>1){
            std::cout<<all[i].hi<<" "<<all[i].lo;
            for(std::size_t j=i;j<end;j++)std::cout<<" "<<all[j].x;
            std::cout<<"\n";
        }i=end;
    }
}
