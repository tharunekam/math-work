// Check every prime up to the specified next candidate using exact modular exponentiation.
#include <cstdint>
#include <iostream>
#include <vector>
using U=std::uint64_t;
U power(U a,U n,U m){
    U r=1;
    while(n){
        if(n&1)r=(U)(((__uint128_t)r*a)%m);
        a=(U)(((__uint128_t)a*a)%m);
        n>>=1;
    }
    return r;
}
int main(){
    const U limit=56598313;
    std::vector<bool> prime(limit+1,true);
    prime[0]=prime[1]=false;
    for(U i=2;i*i<=limit;++i)
        if(prime[i])for(U j=i*i;j<=limit;j+=i)prime[j]=false;
    U checked=0,found=0;
    std::cout<<"{\"inclusive_prime_interval\":[7,"<<limit<<"],\"base_ten_wieferich_primes\":[";
    for(U p=7;p<=limit;++p)if(prime[p]){
        ++checked;
        if(power(10,p-1,p*p)==1){
            if(found++)std::cout<<',';
            std::cout<<p;
        }
    }
    std::cout<<"],\"primes_checked\":"<<checked<<"}\n";
}
