// Independent exact trial division for every fallback prime occurrence.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>
using U=uint64_t;
int main(){std::vector<U> a;U n;while(std::cin>>n){assert(n>=3&&n%2);a.push_back(n);}assert(std::cin.eof());constexpr U R=7100000;std::vector<bool> composite(R/2+1);std::vector<U> p;for(U q=3;q<=R;q+=2)if(!composite[q/2]){p.push_back(q);if(q*q<=R)for(U j=q*q;j<=R;j+=2*q)composite[j/2]=true;}auto work=[&](unsigned t){for(U i=t;i<a.size();i+=4){U v=a[i];assert(v<=R*R);for(U q:p){if(q*q>v)break;assert(v%q);}}};std::thread ts[4];for(unsigned t=0;t<4;++t)ts[t]=std::thread(work,t);for(auto& t:ts)t.join();std::cout<<a.size()<<" exact trial divisions verified\n";}
