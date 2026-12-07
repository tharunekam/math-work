#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
U powmod(U a,U k,U m) {
    U value=1%m;
    while(k) {
        if(k&1) value=value*a %m;
        a=a*a%m;
        k/=2;
    }
    return value;
}
int main(int argc,char**argv) {
    if(argc!=7) return 2;
    U c=std::stoull(argv[1]),d=std::stoull(argv[2]),length=std::stoull(argv[3]),period=std::stoull(argv[4]);
    unsigned tmax=std::stoul(argv[5]),limit=std::stoul(argv[6]);
    if(limit>1000000000 || length<10 || !period || !c || !d) return 2;
    std::vector<bool> composite(limit+1);
    std::vector<unsigned> factor(tmax+1);
    for(U p=2;p<=limit;++p) {
        if(composite[p]) continue;
        if(p*p<=limit) for(U k=p*p;k<=limit;k+=p) composite[k]=true;
        if((10*c)%p==0 || d%p==0) continue;
        const U h=powmod(10,period,p), v0=(10*c%p)*powmod(10,length,p)%p;
        if(h==1 && v0!=p-1) continue;
        U v=v0;
        unsigned i=0;
        for(;i<=tmax;++i) {
            if(v==p-1) {
                if(!factor[i]) factor[i]=p;
                U z=h;
                unsigned order=1;
                while(z!=1 && i+order<=tmax) {
                    z=z*h%p; ++order;
                }
                if(z==1) for(U t=i+order;t<=tmax;t+=order)
                    if(!factor[t]) factor[t]=p;
                break;
            }
            v=v*h%p;
            if(v==v0) break;
        }
    }
    unsigned survivors=0;
    std::cout<<"F="<<d+10<<" C="<<c<<" d="<<d<<" L0="<<length<<" period="<<period<<" tmax="<<tmax<<" sieve="<<limit<<"\n";
    for(unsigned t=0;t<=tmax;++t) {
        std::cout<<t<<" "<<factor[t]<<"\n";
        if(!factor[t]) ++survivors;
    }
    std::cout<<"survivors="<<survivors<<" covered="<<tmax+1-survivors<<"\n";
}
