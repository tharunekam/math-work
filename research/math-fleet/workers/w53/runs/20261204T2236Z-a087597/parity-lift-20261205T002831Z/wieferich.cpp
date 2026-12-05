#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;
using U=__uint128_t;
uint64_t power(uint64_t a,uint64_t e,uint64_t m){uint64_t r=1;while(e){if(e&1)r=U(r)*a%m;a=U(a)*a%m;e>>=1;}return r;}
int main(int argc,char**argv){uint32_t N=stoul(argv[1]);vector<bool> composite(N+1);for(uint64_t p=2;p*p<=N;++p)if(!composite[p])for(uint64_t j=p*p;j<=N;j+=p)composite[j]=true;uint64_t count=0;for(uint64_t p=3;p<=N;p+=2)if(p!=5&&!composite[p]){++count;if(power(10,p-1,p*p)==1)cout<<"prime "<<p<<"\n";}cout<<"bound "<<N<<" tested "<<count<<"\n";}
