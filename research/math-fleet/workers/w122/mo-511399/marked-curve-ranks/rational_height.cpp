#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <vector>
using Z=mpz_class;
using U=unsigned long;
constexpr int wheel=3*5*7*11;
constexpr std::array<int,14> primes{3,5,7,11,13,17,19,23,29,31,37,41,43,47};
int main(int argc,char**argv){
    if(argc!=3)return 2;int P=std::atoi(argv[1]),D=std::atoi(argv[2]);U a,b,c;
    while(std::cin>>a>>b>>c){
        std::array<std::vector<bool>,primes.size()> allowed;
        for(size_t i=0;i<primes.size();++i){
            auto l=primes[i];std::vector<bool> sq(l);
            for(int x=0;x<l;++x)sq[x*x%l]=true;
            allowed[i].resize(l*l);
            for(U q=0;q<(U)l;++q)for(U x=0;x<(U)l;++x)
                allowed[i][q*l+x]=sq[(q*((q+a*x)%l)*((q+b*x)%l)*((q+c*x)%l))%l];
        }
        std::cout<<"[["<<a<<","<<b<<","<<c<<"],[";bool comma=false;U checked=0,qs=0;
        for(int q=1;q<=D;++q){
            U co=q;bool possible=true;
            for(U d=2;d<=co;++d)if(co%d==0){
                int k=0;while(co%d==0){co/=d;++k;}
                if(k%2 && a%d && b%d && c%d){possible=false;break;}
            }
            if(!possible)continue;++qs;
            std::array<int,primes.size()> pos{};for(size_t i=0;i<primes.size();++i)pos[i]=(q%primes[i])*primes[i];
            auto check=[&](int x){
                if(!x || (q==1 && x>0) || std::gcd(q,std::abs(x))!=1)return;
                for(size_t i=4;i<primes.size();++i){int mod=x%primes[i];if(mod<0)mod+=primes[i];if(!allowed[i][pos[i]+mod])return;}
                ++checked;Z X=x;Z n=Z(q)*(q+a*X)*(q+b*X)*(q+c*X);
                if(n<=0 || !mpz_perfect_square_p(n.get_mpz_t()))return;
                Z y=sqrt(n);if(comma)std::cout<<",";comma=true;std::cout<<"["<<x<<","<<q<<",\""<<y<<"\"]";
            };
            for(int base=0;base<wheel;++base){
                bool ok=true;for(size_t i=0;i<4;++i)if(!allowed[i][pos[i]+base%primes[i]]){ok=false;break;}
                if(!ok)continue;
                for(int x=base;x<=P;x+=wheel)check(x);
                for(int x=base-wheel;x>=-std::min<int>(P,q/a);x-=wheel)check(x);
            }
        }
        std::cout<<"],"<<qs<<","<<checked<<"]\n";std::cout.flush();
    }
}
