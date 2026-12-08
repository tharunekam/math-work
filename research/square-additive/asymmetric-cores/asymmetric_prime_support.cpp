// Search all marked five-label charts at prescribed large squarefree denominators.
// Usage: support_engine k-lower k-upper p1 p2 ... < normalized chart input.
#include "asymmetric_graph.hpp"
#include <gmpxx.h>
#include <set>
#include <cassert>

constexpr std::array<int,10> sieve_primes={31,37,41,43,47,53,59,61,67,71};
using ModVector=std::array<std::uint8_t,10>;
struct Allocation {std::uint16_t a,b;ModVector ratio;};
struct Known { mpz_class num,den; };
struct Five { int id;std::array<Known,3> fixed; };
struct Support {
    std::vector<int> primes;
    std::vector<mpz_class> products;
    std::vector<Allocation> allocations;
    std::array<std::array<int,73>,10> inverses{};
    Support(int lo,int hi,unsigned any,std::vector<int> pp):primes(std::move(pp)),products(1U<<primes.size()){
        for(std::size_t i=0;i<sieve_primes.size();++i) {
            const int p=sieve_primes[i];inverses[i][1]=1;
            for(int j=2;j<p;++j)inverses[i][j]=p-p/j*inverses[i][p%j]%p;
        }
        products[0]=1;
        std::vector<ModVector> reduce(products.size());
        for(unsigned s=0;s<products.size();++s){
            if(s)products[s]=products[s&(s-1)]*primes[__builtin_ctz(s)];
            for(std::size_t i=0;i<sieve_primes.size();++i)reduce[s][i]=mpz_fdiv_ui(products[s].get_mpz_t(),sieve_primes[i]);
        }
        std::size_t count=0;
        for(unsigned mask=1;mask<products.size();++mask){
            const int k=__builtin_popcount(mask);
            if(k>=lo && k<=hi && (!any || mask&any))count+=std::size_t(1)<<(k-1);
        }
        allocations.reserve(count);
        for(unsigned mask=1;mask<products.size();++mask){
            const int k=__builtin_popcount(mask);
            if(k<lo||k>hi||(any && !(mask&any)))continue;
            const unsigned first=mask&-mask;
            for(unsigned a=mask;;a=(a-1)&mask){
                if(a&first){
                    Allocation t;t.a=a;t.b=mask^a;
                    for(std::size_t i=0;i<sieve_primes.size();++i)
                        t.ratio[i]=reduce[a][i]*inverses[i][reduce[t.b][i]]%sieve_primes[i];
                    allocations.push_back(t);
                }
                if(a==0)break;
            }
        }
    }
    unsigned divisors(u64 x)const {
        unsigned m=0;
        for(std::size_t i=0;i<primes.size();++i)if(x%primes[i]==0)m|=1U<<i;
        return m;
    }
};

struct Stats { u64 candidates=0,overlap=0,survivors=0,hits=0; };
using Masks=std::array<std::array<u64,73>,10>;

Stats scan(u64 D,const std::vector<Five>& charts,const Support& engine) {
    Stats s;
    if(D%4==2)return s;
    const u64 D0=D%4==0?D/4:D;
    const int half=D%4==0?1:2;
    Masks square_mask{};
    for(std::size_t i=0;i<sieve_primes.size();++i){
        const int p=sieve_primes[i]; bool square_mod[73]={};
        for(int v=0;v<p;++v)square_mod[v*v%p]=true;
        for(std::size_t j=0;j<charts.size();++j){
            for(int n=0;n<p;++n){
                bool fits=true;
                for(const auto& x:charts[j].fixed){
                    const int d=mpz_fdiv_ui(x.den.get_mpz_t(),p);
                    if(!d)continue;
                    const int a=mpz_fdiv_ui(x.num.get_mpz_t(),p);
                    if(!square_mod[(a+(n*d%p)*(n*d%p))%p]){fits=false;break;}
                }
                if(fits)square_mask[i][n]|=u64(1)<<j;
            }
        }
    }
    const auto test_factor=[&](u64 e,u64 f){
        const unsigned ban_a=engine.divisors(f),ban_b=engine.divisors(e);
        Masks passing{};
        for(std::size_t i=0;i<sieve_primes.size();++i){
            const int p=sieve_primes[i];
            for(int r=1;r<p;++r){
                const int z=(int(f%p)*engine.inverses[i][r]-int(e%p)*r)%p;
                int v=z*engine.inverses[i][half]%p;if(v<0)v+=p;
                passing[i][r]=square_mask[i][v];
            }
        }
        for(const Allocation& t:engine.allocations){
            if((t.a&ban_a)||(t.b&ban_b)){++s.overlap;continue;}
            ++s.candidates;
            u64 live=passing[0][t.ratio[0]] & passing[1][t.ratio[1]] & passing[2][t.ratio[2]];
            if(!live)continue;
            for(std::size_t i=3;i<sieve_primes.size()&&live;++i)live&=passing[i][t.ratio[i]];
            if(!live)continue;
            const mpz_class &u=engine.products[t.a],&v=engine.products[t.b];
            mpz_class n=(f*v*v-e*u*u)/half;if(n<0)n=-n;
            mpz_class q=u*v,n2=n*n,q2=q*q;
            while(live){
                int j=__builtin_ctzll(live);live&=live-1;++s.survivors;
                bool ok=true;
                for(const auto& x:charts[j].fixed){
                    mpz_class N=n2*x.den*x.den+x.num*q2;
                    if(N<0||!mpz_perfect_square_p(N.get_mpz_t())){ok=false;break;}
                }
                if(ok){++s.hits;std::cout<<"hit "<<charts[j].id<<" "<<n<<" "<<q<<std::endl;}
            }
        }
    };
    for(u64 e=1;e<=D0/e;++e)if(D0%e==0){
        test_factor(e,D0/e);
        if(e!=D0/e)test_factor(D0/e,e);
    }
    return s;
}

int main(int argc,char**argv) {
    if(argc<4||argc>20)return 2;
    int lo=std::stoi(argv[1]),hi=std::stoi(argv[2]);
    if(lo<1||hi<lo||hi>argc-3)return 3;
    std::vector<int> primes;std::set<int> unique;int suffix=-1;
    for(int i=3;i<argc;++i){
        if(std::string(argv[i])=="+"){if(suffix>=0)return 4;suffix=primes.size();continue;}
        int p=std::stoi(argv[i]);
        if(p<3||p>1000000||p%2==0||factor(p)!=std::map<u64,int>{{(u64)p,1}}||
            !unique.insert(p).second||std::find(sieve_primes.begin(),sieve_primes.end(),p)!=sieve_primes.end())return 4;
        primes.push_back(p);
    }
    if(hi>int(primes.size()) || primes.size()>16 || suffix==int(primes.size()))return 4;
    const unsigned any=suffix<0?0:((1U<<primes.size())-1)^((1U<<suffix)-1);
    Support engine(lo,hi,any,primes);
    std::map<u64,std::vector<Five>> groups;int id;u64 D;
    while(std::cin>>id>>D){
        if(D==0||D>1000000000)return 5;
        Five c;c.id=id;for(auto& s:c.fixed)if(!(std::cin>>s.num>>s.den)||s.den<=0)return 6;
        groups[D].push_back(c);
    }
    for(const auto& [d,charts]:groups)for(std::size_t i=0;i<charts.size();i+=64){
        std::vector<Five> part(charts.begin()+i,charts.begin()+std::min(i+64,charts.size()));
        Stats s=scan(d,part,engine);
        std::cout<<"group "<<d<<" "<<part.front().id<<" "<<part.size()<<" "<<s.candidates<<" "<<s.survivors<<" "<<s.hits<<" "<<s.overlap<<std::endl;
    }
}
