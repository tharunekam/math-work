#include <cstdint>
#include <iostream>
#include <vector>
using u64=uint64_t; using u128=__uint128_t;
u64 power(u64 a,u64 e,u64 m){u64 v=1;while(e){if(e&1)v=u128(v)*a%m;a=u128(a)*a%m;e>>=1;}return v;}
int main(){const int N=56598313;std::vector<bool> comp(N+1);for(int i=2;i<=N/i;i++)if(!comp[i])for(int j=i*i;j<=N;j+=i)comp[j]=true;u64 count=0;for(int p=3;p<=N;p+=2)if(p!=5&&!comp[p]){++count;if(power(10,p-1,u64(p)*p)==1)std::cout<<p<<"\n";}std::cout<<"tested "<<count<<" primes\n";}
