// Extend rational five-label charts [0,D,s1,s2,s3] using every reduced q in a band.
#include "asymmetric_graph.hpp"
#include <cassert>
#include <limits>

struct GapChart { int id; std::array<Label,3> s; };
struct ResidueChart {
    int prime;
    std::vector<int> inverse;
    std::vector<u64> mask;
    ResidueChart(int p,const std::vector<GapChart>& charts): prime(p),inverse(p),mask(p+1) {
        std::vector<bool> qr(p);
        for(int i=0;i<p;++i) qr[i*i%p]=true;
        inverse[1]=1;
        for(int j=2;j<p;++j) inverse[j]=p-(p/j)*inverse[p%j]%p;
        for(std::size_t k=0;k<charts.size();++k) {
            u64 bit=u64(1)<<k;
            mask[p]|=bit;
            for(int z=0;z<p;++z) {
                bool pass=true;
                for(Label s:charts[k].s) {
                    int f=s.q%p;
                    if(f==0) continue;
                    int v=int(s.top%p); if(v<0)v+=p;
                    if(!qr[(z*z+v*inverse[f]%p*inverse[f])%p]){pass=false;break;}
                }
                if(pass) mask[z]|=bit;
            }
        }
    }
};

struct Counters { u64 valid=0,possible=0,hit=0; };
const std::array<int,10> filter_primes={31,37,41,43,47,53,59,61,67,71};
using Factors=std::vector<std::pair<u64,int>>;

std::vector<Factors> factorizations(int maxq){
    std::vector<int> smallest(maxq+1);
    for(int i=2;i<=maxq;++i) if(!smallest[i]) {
        smallest[i]=i;
        if(i<=maxq/i) for(int j=i*i;j<=maxq;j+=i) if(!smallest[j])smallest[j]=i;
    }
    std::vector<Factors> facts(maxq+1);
    for(int i=2;i<=maxq;++i){
        int n=i;
        while(n>1){
            const int p=smallest[n];int e=0;
            do{n/=p;++e;}while(n%p==0);
            facts[i].emplace_back(p,e);
        }
    }
    return facts;
}

Counters run_group(u64 D,const std::vector<GapChart>& charts,int lo,int hi,const std::vector<Factors>& facts){
    std::vector<ResidueChart> sieve;
    for(int p:filter_primes)sieve.emplace_back(p,charts);
    const auto base=factor(D);
    const u64 fullmask=sieve[0].mask.back();
    Counters counts;
    for(int q=lo;q<=hi;++q){
        const u64 qq=u64(q)*q, diff=D*qq;
        if(diff%4==2)continue;
        const bool scale2=diff%4==0;
        const u64 P=scale2?diff/4:diff;
        auto factors=base;
        for(auto [p,e]:facts[q])factors[p]+=2*e;
        if(scale2)factors[2]-=2;
        std::vector<u64> small{1};
        for(auto [p,e]:factors) {
            const auto old=small.size(); u64 power=1;
            for(int j=1;j<=e;++j) {
                power*=p;
                if(q%p==0 && j<e) continue;
                for(std::size_t i=0;i<old;++i){
                    const u64 div=power*small[i];
                    if(div<=P/div)small.push_back(div);
                }
            }
        }
        std::array<int,10> inv{};
        for(std::size_t k=0;k<sieve.size();++k)inv[k]=sieve[k].inverse[q%filter_primes[k]];
        for(const u64 l:small){
            const u64 h=P/l;
            const u64 n=scale2?h-l:(h-l)/2;
            if(std::gcd(n,u64(q))!=1)continue;
            ++counts.valid;
            u64 active=fullmask;
            for(std::size_t k=0;k<filter_primes.size() && active;++k){
                const int p=filter_primes[k];
                if(inv[k])active &=sieve[k].mask[(n%p)*inv[k]%p];
            }
            const i128 n2=i128(n)*n;
            while(active){
                const int j=__builtin_ctzll(active);active&=active-1;++counts.possible;
                bool ok=true;
                for(auto s:charts[j].s)if(!square(n2*s.q*s.q+s.top*qq)){ok=false;break;}
                if(ok){++counts.hit;std::cout<<"hit "<<charts[j].id<<" "<<n<<" "<<q<<std::endl;}
            }
        }
    }
    return counts;
}

int main(int argc,char**argv) {
    if(argc!=3) return 2;
    const int lo=std::stoi(argv[1]),hi=std::stoi(argv[2]);
    if(lo<1||hi<lo||hi>1000000)return 3;
    const auto facts=factorizations(hi);
    int id;u64 D;
    std::map<u64,std::vector<GapChart>> groups;
    while(std::cin>>id>>D){
        if(D==0 || D>100000)return 4;
        GapChart c;c.id=id;
        for(auto& s:c.s){
            std::int64_t a;int z;std::cin>>a>>z;
            if(z<1||z>1000||!std::cin)return 5;
            // Every evaluated integer fits a signed 128-bit word under these bounds.
            const long double limit=std::ldexp(1.0L,126),mx=(long double)D*hi*hi;
            if(mx*mx*z*z+std::abs((long double)a)*hi*hi>limit)return 6;
            s={a,z};
        }
        groups[D].push_back(c);
    }
    for(const auto& [gap,all]:groups){
        for(std::size_t i=0;i<all.size();i+=64){
            std::vector<GapChart> group(all.begin()+i,all.begin()+std::min(i+64,all.size()));
            auto v=run_group(gap,group,lo,hi,facts);
            std::cout<<"group "<<gap<<" "<<group.front().id<<" "<<group.size()<<" "<<v.valid<<" "<<v.possible<<" "<<v.hit<<std::endl;
        }
    }
}
