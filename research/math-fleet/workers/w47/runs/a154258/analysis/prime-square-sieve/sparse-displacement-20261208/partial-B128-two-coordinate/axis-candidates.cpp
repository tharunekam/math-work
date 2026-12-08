// Enumerate same-parity Fibonacci alternatives while leaving the other summand fixed.
// GMP probable primality only selects inputs for the separate certificate checker.
#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using Int=mpz_class;
int main(int argc,char** argv) {
    if(argc!=5) return 2;
    Int m(argv[1]),square=m*m;
    const bool squared=std::string(argv[2])=="squared";
    std::vector<Int> f{0,1};
    while(f.back()<=square) f.push_back(f[f.size()-1]+f[f.size()-2]);
    std::vector<Int> v=f;
    if(squared)for(auto& x:v)x*=x;
    std::vector<int> primes;
    for(int t=3;t<=6000;t+=2) {
        bool prime=true;
        for(int p:primes){if(p*p>t)break;if(t%p==0){prime=false;break;}}
        if(prime)primes.push_back(t);
    }
    int end=2;
    while(v.at(end)<square/2)++end;
    std::vector<std::vector<unsigned short>> mods(end,std::vector<unsigned short>(primes.size()));
    for(int i=2;i<end;++i)for(size_t j=0;j<primes.size();++j)
        mods[i][j]=mpz_fdiv_ui(v[i].get_mpz_t(),primes[j]);
    std::vector<int> root;
    for(int p:primes)root.push_back(mpz_fdiv_ui(square.get_mpz_t(),p));
    for(int i=std::atoi(argv[3]);i<std::atoi(argv[4])&&v.at(i)<=2*m;++i) {
        std::vector<int> alt;
        for(int k=2;k<end;++k)if(k!=i&&mpz_odd_p(f[k].get_mpz_t())==mpz_odd_p(f[i].get_mpz_t()))alt.push_back(k);
        std::sort(alt.begin(),alt.end(),[&](int a,int b){
            Int da=abs(v[a]-v[i]),db=abs(v[b]-v[i]);return da==db?a<b:da<db;});
        std::vector<int> reject(primes.size());
        for(size_t j=0;j<primes.size();++j)reject[j]=(root[j]+mods[i][j])%primes[j];
        int tested=0,found=0;
        for(int k:alt) {
            bool passed=true;
            for(size_t j=0;j<primes.size();++j)if(reject[j]==mods[k][j]){passed=false;break;}
            if(!passed) continue;
            ++tested;
            Int d=v[k]-v[i],p=square-d;
            if(d==0||p<=2||!mpz_odd_p(p.get_mpz_t())) throw std::runtime_error("residual arithmetic");
            if(!mpz_probab_prime_p(p.get_mpz_t(),32))continue;
            std::cout<<i<<' '<<k<<' '<<d<<' '<<p<<' '<<tested<<std::endl;
            found=1;break;
        }
        if(!found)std::cout<<i<<" 0 0 0 "<<tested<<std::endl;
    }
}
