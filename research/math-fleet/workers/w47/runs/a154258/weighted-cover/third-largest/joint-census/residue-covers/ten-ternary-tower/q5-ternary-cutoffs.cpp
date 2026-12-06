#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>
using U=std::uint64_t;
using B=unsigned __int128;
std::pair<U,U> fib(U n,U m) {
    U a=0,b=1;
    int bits=64-__builtin_clzll(n);
    for(int i=bits-1;i>=0;--i) {
        U c=B(a)*((2*b+m-a)%m)%m;
        U d=(B(a)*a+B(b)*b)%m;
        if((n>>i)&1) {a=d;b=(c+d)%m;} else {a=c;b=d;}
    }
    return {a,b};
}
bool identity(U n,U m) {return fib(n,m)==std::pair<U,U>{0,1};}
int main(int argc,char**argv) {
    if(argc!=4) throw std::runtime_error("expected b, j, cutoff multiplier");
    const U b=std::stoull(argv[1]), j=std::stoull(argv[2]), mul=std::stoull(argv[3]);
    if((b!=1&&b!=2&&b!=5&&b!=10)||j<10||j>25||mul<1)throw std::runtime_error("outside proved search range");
    U h=b;
    for(U i=0;i<=j;++i)h*=3;
    if(B(h)*mul>=(B(1)<<62))throw std::runtime_error("use wider modular addition");
    const U limit=h*mul, T=2*h;
    std::vector<int> small;
    for(int n=2;n<1000;++n)if(std::none_of(small.begin(),small.end(),[n](int q){return n%q==0;}))small.push_back(n);
    std::set<U> positive;U attempts=0,sieved=0;
    auto check=[&](U x) {
        if(x>limit) return;
        ++attempts;
        for(auto q:small)if(x%q==0){if(x==U(q))throw std::runtime_error("prime removed");return;}
        ++sieved;
        if(!identity(T,x))return;
        for(U q : {2,3,5})if(T%q==0&&identity(T/q,x))return;
        positive.insert(x);
    };
    for(U k=1;k<=mul;++k){check(k*h-1);if(k%2==0)check(k*h+1);}
    std::cout<<"{\"b\":"<<b<<",\"j\":"<<j<<",\"T\":\""<<T<<"\",\"bound\":\""<<limit
             <<"\",\"attempts\":"<<attempts<<",\"after_trial_division\":"<<sieved<<",\"candidates\":[";
    bool first=true;for(auto x:positive){if(!first)std::cout<<",";first=false;std::cout<<"\""<<x<<"\"";}
    std::cout<<"]}\n";
}
