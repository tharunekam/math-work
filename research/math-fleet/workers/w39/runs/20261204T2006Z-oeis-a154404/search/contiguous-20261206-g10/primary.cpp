#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <thread>
#include <vector>
using u64=uint64_t; using u128=__uint128_t;
constexpr u64 LO=50004294967297ULL, N=1ULL<<29, HI=LO+N-1, W=1ULL<<24, B=LO-W;
constexpr u64 PART=1ULL<<24, PER=N/2;
static_assert(LO%2==1 && B%2==1 && N%PART==0);
static u64 mul(u64 x,u64 y,u64 m){return (u128)x*y%m;}
static u64 power(u64 x,u64 k,u64 m){u64 r=1;for(;k;k>>=1,x=mul(x,x,m))if(k&1)r=mul(r,x,m);return r;}
static bool prime(u64 n){
    if(n<3 || !(n&1))return false;
    for(u64 p:{3,5,7,11,13,17,19,23,29,31,37})if(n%p==0)return n==p;
    u64 d=n-1; int s=0;while(!(d&1)){d>>=1;++s;}
    for(u64 a:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}){
        if(a%n==0)continue;
        u64 x=power(a%n,d,n); if(x==1||x==n-1)continue;
        bool ok=false;for(int j=1;j<s;++j){x=mul(x,x,n);if(x==n-1){ok=true;break;}}
        if(!ok)return false;
    }return true;
}
static std::vector<u64> shifts(){
    std::vector<u64> f,c,h;u64 a=1,b=2;while(a<=HI-3){f.push_back(a);u64 next=a+b;a=b;b=next;}
    for(u64 t=1,v=1;v<=HI-3;++t){c.push_back(v);u128 num=(u128)v*2*(2*t+1);assert(num%(t+2)==0);u128 next=num/(t+2);if(next>HI-3)break;v=(u64)next;}
    for(u64 x:f)for(u64 y:c)if(x+y<=HI-3)h.push_back(x+y);
    std::sort(h.begin(),h.end());h.erase(std::unique(h.begin(),h.end()),h.end());
    std::cout<<"f="<<f.size()<<" c="<<c.size()<<" shifts="<<h.size()<<'\n';return h;
}
int main(){
    auto h=shifts();u64 limit=(u64)std::sqrt((long double)HI);while((limit+1)*(limit+1)<=HI)++limit;while(limit*limit>HI)--limit;
    std::vector<bool> small(limit+1,true);small[0]=small[1]=false;
    std::vector<u64> primes;for(u64 p=2;p<=limit;++p)if(small[p]){if(p>2)primes.push_back(p);if(p*p<=limit)for(u64 j=p*p;j<=limit;j+=p)small[j]=false;}
    const u64 size=(HI-B)/2+1; std::vector<u64> bits((size+63)/64+1,~0ULL);
    for(u64 p:primes){u64 m=(B+p-1)/p*p;if(!(m&1))m+=p;for(u64 j=(m-B)/2;j<size;j+=p)bits[j/64]&=~(1ULL<<(j%64));}
    std::vector<u64> cov[2]={std::vector<u64>(PER/64),std::vector<u64>(PER/64)};
    u64 fast[2]={0,0};for(u64 d:h){if(d>W)break;unsigned e=d&1; // LO odd; even d corresponds to odd n (e=0), odd d even n (e=1)
        u64 start=(LO+e-d-B)/2;assert(B+2*start==LO+e-d);u64 q=start/64,rem=start%64;++fast[e];
        auto& out=cov[e];
        if(!rem){for(u64 j=0;j<out.size();++j)out[j]|=bits[q+j];}
        else{for(u64 j=0;j<out.size();++j)out[j]|=(bits[q+j]>>rem)|(bits[q+j+1]<<(64-rem));}
    }
    std::cout<<"lo="<<LO<<" hi="<<HI<<" N="<<N<<" window="<<W<<" base_primes="<<primes.size()<<" fast_odd="<<fast[0]<<" fast_even="<<fast[1]<<'\n';
    struct Result{u64 miss=0,good=0,zero=0;};std::vector<Result> result(N/PART);
    // Each thread handles disjoint target intervals. Full deterministic primality fallback for every hole.
    auto work=[&](unsigned tid){std::ofstream witness("primary-fallback-"+std::to_string(tid)+".tsv");
        for(u64 k=tid;k<N/PART;k+=4){auto& z=result[k];for(unsigned e=0;e<2;++e){
            for(u64 j=k*PART/128;j<(k+1)*PART/128;++j){u64 missing=~cov[e][j];while(missing){unsigned b=__builtin_ctzll(missing);missing&=missing-1;++z.miss;
                u64 n=LO+2*(j*64+b)+e;bool found=false;for(u64 d:h){if(d>n-3)break;if(d<=W||(d&1)!=e)continue;u64 p=n-d;if(prime(p)){found=true;++z.good;witness<<n<<'\t'<<d<<'\t'<<p<<'\n';break;}}
                if(!found){++z.zero;witness<<n<<"\tZERO\n";}
            }}
        }}
        witness.close();assert(witness.good());
    };
    std::vector<std::thread> threads;for(unsigned t=0;t<4;++t)threads.emplace_back(work,t);for(auto& t:threads)t.join();
    u64 total=0,miss=0,zero=0;for(u64 k=0;k<result.size();++k){auto z=result[k];assert(z.good+z.zero==z.miss);u64 represented=PART-z.zero;total+=represented;miss+=z.miss;zero+=z.zero;std::cout<<k<<'\t'<<LO+k*PART<<'\t'<<LO+(k+1)*PART-1<<'\t'<<represented<<'\t'<<z.miss<<'\t'<<z.good<<'\t'<<z.zero<<'\n';}
    std::cout<<"represented="<<total<<" fallback="<<miss<<" zeros="<<zero<<'\n';return zero?2:0;
}
