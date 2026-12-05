// For odd p use omega^2+omega+1=0. Inputs a and a+omega have a common
// derivative field GF(2^p); their two partners are obtained by adding 1.
#include <cstdint>
#include <cstdlib>
#include <immintrin.h>
#include <iostream>
#include <unordered_map>
#include <utility>
using U=std::uint32_t;
using V=std::uint64_t;
struct Field {
    U p,low,mask;
    U product(U a,U b) const {
        auto t=_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);
        return static_cast<U>(_mm_cvtsi128_si64(t));
    }
    U reduceProduct(U a,U b) const {
        const auto t=_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);
        V z=static_cast<V>(_mm_cvtsi128_si64(t));
        // The selected low polynomials have degree at most five. Two folds suffice.
        const U high=z>>p;
        const auto f=_mm_clmulepi64_si128(_mm_cvtsi64_si128(high),_mm_cvtsi64_si128(low),0);
        z=(z&mask)^static_cast<V>(_mm_cvtsi128_si64(f));
        return (z&mask)^product(z>>p,low);
    }
    using Pair=std::pair<U,U>;
    Pair mul(Pair x,Pair y) const {
        U ac=reduceProduct(x.first,y.first),bd=reduceProduct(x.second,y.second);
        return {ac^bd,reduceProduct(x.first^x.second,y.first^y.second)^ac};
    }
    Pair power(Pair a,V e) const {
        Pair b{1,0};
        while(e) {
            if(e&1)b=mul(a,b);
            const U x=reduceProduct(a.first,a.first),y=reduceProduct(a.second,a.second);
            a={x^y,y};e>>=1;
        }
        return b;
    }
};
int main(int argc,char**argv) {
    if(argc!=5)return 2;
    U p=std::stoul(argv[1]),low=std::stoul(argv[2]),limit=std::stoul(argv[3]);
    U skip=std::stoul(argv[4]),q=1U<<p; V M=V(q)*q-1;
    Field f{p,low,q-1};
    U s,k;
    while(std::cin>>s>>k){
        V d=0;
        for(U j=0;j<k;++j) d=(d+(1ULL<<((V(j)*s)%(2*p))))%M;
        std::unordered_map<U,std::pair<U,U>> seen;
        bool found=false;
        for(U a=skip;a<q&&a-skip<limit&&!found;a+=2){
            for(U b=0;b<2;++b){
                U y;
                if(b)y=f.power({a,1},d).second;
                else y=f.power({a,0},d%(q-1) ? d%(q-1) : q-1).first^f.power({a^1,0},d%(q-1) ? d%(q-1) : q-1).first;
                U aligned=a;
                if(p>=23) {
                    U v=y,rotA=a;
                    for(U j=1;j<p;++j) {
                        v=f.reduceProduct(v,v);
                        rotA=f.reduceProduct(rotA,rotA)^b;
                        if(v<y){y=v;aligned=rotA;}
                    }
                }
                const U code=2*(aligned&~U(1))+b+1;
                auto& pair=seen[y];
                if(pair.first==code||pair.second==code)continue;
                if(!pair.first)pair.first=code;
                else if(!pair.second)pair.second=code;
                else {
                    std::cout<<p<<','<<low<<','<<s<<','<<k<<','<<d<<','<<y<<','<<pair.first-1<<','<<pair.second-1<<','<<code-1<<'\n';
                    found=true;break;
                }
            }
        }
    }
}
