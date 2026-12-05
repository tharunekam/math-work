// Complete squarefree-kernel support screen using bounded prime sieving, including c>2^64.
#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <unordered_map>
#include <vector>

using U=unsigned long;
struct Entry { U kernel; unsigned x; };
struct Group { mpz_class product=1; std::vector<unsigned> primes; };

int main(int argc,char**argv) {
    if(argc!=4)return 2;
    const unsigned a=std::stoul(argv[1]),b=std::stoul(argv[2]),X=std::stoul(argv[3]);
    if(sizeof(U)<8||!(a>0&&a<b&&b<=24&&X>0&&X<=1000000))return 2;
    const unsigned top=b*X+1;
    std::vector<unsigned> sieve(top+1);
    for(unsigned p=2;p<=top;++p) if(!sieve[p]) {
        sieve[p]=p;
        if(p<=top/p)for(unsigned j=p*p;j<=top;j+=p)if(!sieve[j])sieve[j]=p;
    }
    std::unordered_map<unsigned,std::vector<Entry>> buckets;
    for(unsigned x=1;x<=X;++x) {
        std::array<unsigned,64> primes{};unsigned size=0;
        for(unsigned v:{a*x+1,b*x+1})while(v>1) {
            unsigned p=sieve[v];primes[size++]=p;v/=p;
        }
        std::sort(primes.begin(),primes.begin()+size);
        U kernel=1;unsigned key=1;
        for(unsigned i=0;i<size;) {
            unsigned j=i+1;
            while(j<size&&primes[j]==primes[i])++j;
            if((j-i)%2) { kernel*=primes[i];key=primes[i]; }
            i=j;
        }
        buckets[key].push_back({kernel,x});
    }
    sieve.clear();sieve.shrink_to_fit();
    std::vector<unsigned> keys;
    for(const auto& e:buckets)if(e.first!=1)keys.push_back(e.first);
    std::sort(keys.begin(),keys.end());
    std::vector<Group> groups;
    for(unsigned p:keys) {
        if(groups.empty()||groups.back().primes.size()==128)groups.emplace_back();
        groups.back().primes.push_back(p);groups.back().product*=p;
    }
    // A balanced product makes the one global support gcd economical.
    std::vector<mpz_class> products;
    for(const auto& group:groups)products.push_back(group.product);
    while(products.size()>1) {
        std::vector<mpz_class> next;
        for(std::size_t i=0;i<products.size();i+=2) {
            if(i+1<products.size())next.emplace_back(products[i]*products[i+1]);
            else next.push_back(products[i]);
        }
        products.swap(next);
    }
    const mpz_class primorial=products.empty()?mpz_class(1):products.front();
    mpz_class c;
    while(std::cin>>c) {
        if(c<=b)return 2;
        mpz_class H=(c-a)*(c-b),support;mpz_gcd(support.get_mpz_t(),H.get_mpz_t(),primorial.get_mpz_t());
        std::vector<std::pair<unsigned,mpz_class>> hits;unsigned relevant=0;
        auto test=[&](unsigned key) {
            auto it=buckets.find(key);
            if(it==buckets.end())return;
            for(const Entry& e:it->second) {
                if(!mpz_divisible_ui_p(H.get_mpz_t(),e.kernel))continue;
                ++relevant;
                mpz_class z=1+c*e.x;
                if(!mpz_divisible_ui_p(z.get_mpz_t(),e.kernel))continue;
                z/=e.kernel;
                if(!mpz_perfect_square_p(z.get_mpz_t()))continue;
                mpz_class F=(1+c*e.x)*(1+U(a)*e.x)*(1+U(b)*e.x),y;
                mpz_sqrt(y.get_mpz_t(),F.get_mpz_t());
                if(y*y!=F)std::abort();
                hits.emplace_back(e.x,y);
            }
        };
        test(1);
        for(const auto&group:groups) {
            if(support==1)break;
            mpz_class g;mpz_gcd(g.get_mpz_t(),support.get_mpz_t(),group.product.get_mpz_t());
            if(g==1)continue;
            support/=g;
            for(unsigned p:group.primes)if(mpz_divisible_ui_p(g.get_mpz_t(),p))test(p);
        }
        if(support!=1)return 2;
        std::sort(hits.begin(),hits.end());
        std::cout<<"["<<c<<",[";bool first=true;
        for(const auto&hit:hits){if(!first)std::cout<<",";first=false;std::cout<<"["<<hit.first<<","<<hit.second<<"]";}
        std::cout<<"],"<<relevant<<"]\n";
    }
}
