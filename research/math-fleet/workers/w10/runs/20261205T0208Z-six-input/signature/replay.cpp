// Check an independent three-XOR enumeration by verifying both products exactly.
#include <cmath>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using u64=std::uint64_t;
using u128=__uint128_t;

u64 mix(u64 z) {
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z>>30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z>>27)) * 0x94d049bb133111ebULL;
    return z ^ (z>>31);
}
u64 key(int n, int tag, const std::vector<int>& prime) {
    u64 result=0;
    while (n>1) {
        int p=prime[n];
        bool odd=false;
        do { n/=p; odd=!odd; } while(n%p==0);
        if(odd) result ^= mix(2ULL*p+tag);
    }
    return result;
}
bool square(u128 v) {
    u64 r=static_cast<u64>(std::sqrt(static_cast<long double>(v)));
    while(u128(r)*r>v) --r;
    while(u128(r+1)*(r+1)<=v) ++r;
    return u128(r)*r==v;
}
int main(int argc,char**argv) {
    if(argc!=4)return 2;
    int cap=std::stoi(argv[1]),x=std::stoi(argv[2]),y=std::stoi(argv[3]);
    if(!(0<x && x<y && y<=50 && cap>=4 && cap<=200000))return 2;
    std::vector<int> factor(cap*y+2);
    for(int n=2;n<int(factor.size());++n) {
        if(factor[n])continue;
        for(int k=n;k<int(factor.size());k+=n)if(!factor[k])factor[k]=n;
    }
    std::vector<u64> fingerprint(cap+1);
    std::unordered_map<u64,std::vector<int>> by_key;
    by_key.reserve(2*cap);
    for(int a=2;a<=cap;++a) {
        fingerprint[a]=key(a*x+1,0,factor)^key(a*y+1,1,factor);
        by_key[fingerprint[a]].push_back(a);
    }
    for(int a=2;a<cap;++a)for(int b=a+1;b<cap;++b) {
        auto it=by_key.find(fingerprint[a]^fingerprint[b]);
        if(it==by_key.end())continue;
        for(int c:it->second) if(c>b) {
            auto at=[=](int n){return u128(a*n+1)*(b*n+1)*(c*n+1);};
            if(square(at(x)) && square(at(y)))std::cout<<a<<' '<<b<<' '<<c<<'\n';
        }
    }
}
