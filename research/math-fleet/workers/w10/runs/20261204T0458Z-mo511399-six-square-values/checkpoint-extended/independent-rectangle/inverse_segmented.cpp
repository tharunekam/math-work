#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using u64 = uint64_t;
using u128 = __uint128_t;
u64 isqrt(u64 n) {
    u64 y = std::sqrt((long double)n);
    while ((u128)y*y>n) --y;
    while ((u128)(y+1)*(y+1)<=n) ++y;
    return y;
}
struct Factoring { unsigned part=0,kernel=0; };
std::vector<Factoring> table(unsigned n) {
    std::vector<Factoring> f(n+1); f[1]={1,1};
    for (unsigned p=2;p<=n;p++) {
        if (f[p].part) continue;
        for (unsigned j=p;j<=n;j+=p) {
            if (f[j].part) continue;
            f[j].part=p;
        }
    }
    for (unsigned i=2;i<=n;i++) {
        unsigned p=f[i].part, j=i/p;
        if (j%p==0) { f[i].kernel=f[j/p].kernel; f[i].part=p*f[j/p].part; }
        else { f[i].kernel=p*f[j].kernel; f[i].part=f[j].part; }
    }
    return f;
}
int inverse(int x,int m) {
    int a=x,b=m,c=1,d=0;
    while (b) { int q=a/b,t=a%b; a=b;b=t;t=c-q*d;c=d;d=t; }
    return (c%m+m)%m;
}
std::vector<std::vector<unsigned>> all_unit_roots(unsigned limit) {
    std::vector<std::vector<unsigned>> all(limit+1); all[1]={0};
    for (unsigned n=2;n<=limit;n++) {
        unsigned p=2;while (p*p<=n && n%p) ++p;
        if (n%p) p=n;
        unsigned m=n,q=1;
        while (!(m%p)) {m/=p;q*=p;}
        std::vector<unsigned> r{1}; if (q>2) r.push_back(q-1);
        if (p==2 && q>=8) {r.push_back(q/2-1);r.push_back(q/2+1);}
        auto inv=inverse(m%q,q);
        for (auto s:all[m]) for (auto t:r) {
            auto correction=(u64)((t+q-(s%q))%q)*inv%q;
            all[n].push_back(s+m*correction);
        }
    }
    return all;
}
std::vector<Factoring> progression(unsigned coeff,unsigned X,const std::vector<unsigned>& primes) {
    std::vector<Factoring> result(X+1,{1,1});std::vector<u64> rem(X+1);
    for(unsigned x=1;x<=X;x++) rem[x]=(u64)coeff*x+1;
    for(unsigned p:primes){
        if((u64)p*p>(u64)coeff*X+1)break;
        if(coeff%p==0)continue;
        unsigned first=p-inverse(coeff%p,p);
        for(unsigned x=first;x<=X;x+=p){
            unsigned exponent=0;while(rem[x]%p==0){rem[x]/=p;exponent++;}
            for(unsigned j=0;j<exponent/2;j++)result[x].part*=p;
            if(exponent%2)result[x].kernel*=p;
        }
    }
    for(unsigned x=1;x<=X;x++)result[x].kernel*=rem[x];
    return result;
}
int main(int argc,char**argv) {
    if(argc!=8) {std::cerr<<"args: a_low a_high b_low b_high x_max c_max min_count\n";return 2;}
    unsigned al=std::stoul(argv[1]), ah=std::stoul(argv[2]), bl=std::stoul(argv[3]), bh=std::stoul(argv[4]), X=std::stoul(argv[5]);
    u64 C=std::stoull(argv[6]); unsigned threshold=std::stoul(argv[7]);
    if((u64)bh*X+1>UINT32_MAX || (u128)C*X+1>UINT64_MAX)return 3;
    std::vector<unsigned> primes;unsigned top=isqrt((u64)bh*X+1);std::vector<bool> sieve(top+1,true);for(unsigned p=2;p<=top;p++)if(sieve[p]){primes.push_back(p);for(u64 j=(u64)p*p;j<=top;j+=p)sieve[j]=false;}
    auto roots=all_unit_roots(X); u64 pairs=0,incidences=0; unsigned best=0;
    auto tm=std::chrono::steady_clock::now();
    for(unsigned a=al;a<=ah;a++) {auto fa=progression(a,X,primes);for(unsigned b=std::max(bl,a+1);b<=bh;b++) {auto fb=progression(b,X,primes);
        pairs++;
        std::vector<std::pair<u64,unsigned>> accepted;
        for(unsigned x=1;x<=X;x++) {
            auto l=fa[x], r=fb[x];auto g=std::gcd(l.kernel,r.kernel);
            u64 K=(u64)(l.kernel/g)*(r.kernel/g), Q=(u64)l.part*r.part*g;
            u64 high=isqrt((C*x+1)/K), low=isqrt(((u64)b*x+1)/K);
            for(auto z:roots[x]) {
                u64 start=Q%x*z%x;
                if(start<=low) start+=((low-start)/x+1)*x;
                for (u64 y=start;y<=high;y+=x) {
                    u64 c=(K*y*y-1)/x;
                    if (c>b) accepted.emplace_back(c,x);
                }
            }
        }
        incidences+=accepted.size();std::sort(accepted.begin(),accepted.end());
        for (size_t it=0;it<accepted.size();) {
            size_t j=it+1;while(j<accepted.size() && accepted[it].first==accepted[j].first) j++;
            auto count=(unsigned)(j-it);best=std::max(best,count);
            if(count>=threshold && std::gcd(std::gcd((u64)a,(u64)b),accepted[it].first)==1) {
                std::cout<<a<<'\t'<<b<<'\t'<<accepted[it].first<<'\t'<<count;
                for(size_t k=it;k<j;k++) std::cout<<'\t'<<accepted[k].second;
                std::cout<<'\n';
            }
            it=j;
        }
    }
    }
    double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-tm).count();
    std::cerr<<"pairs="<<pairs<<" incidences="<<incidences<<" maximum="<<best<<" seconds="<<sec<<"\n";
}
