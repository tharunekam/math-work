// Exact independent primality check of every recorded fallback prime, using trial division.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>
using U=uint64_t;
int main(){U n;std::vector<U> values;while(std::cin>>n){assert(n>=3&&n%2);values.push_back(n);}assert(std::cin.eof());constexpr unsigned root=7100000;std::vector<bool> mark(root+1,true);std::vector<unsigned> primes;for(unsigned p=2;p<=root;++p)if(mark[p]){primes.push_back(p);if(U(p)*p<=root)for(unsigned j=p*p;j<=root;j+=p)mark[j]=false;}auto work=[&](unsigned t){for(U i=t;i<values.size();i+=4){U q=values[i];assert(q<=U(root)*root);for(U p:primes){if(p*p>q)break;assert(q%p!=0);}}};std::thread ts[4];for(unsigned i=0;i<4;++i)ts[i]=std::thread(work,i);for(auto& t:ts)t.join();std::cout<<values.size()<<" exact trial divisions verified\n";}
