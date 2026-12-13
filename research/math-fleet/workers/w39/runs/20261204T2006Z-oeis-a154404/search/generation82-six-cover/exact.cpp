// Third implementation: complete indexed census on low-prefix targets.
// Use an odd Eratosthenes sieve for prime divisors and exact trial division.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using U=uint64_t; using W=__uint128_t;
int main(){
 std::vector<U> ns;U n;while(std::cin>>n)ns.push_back(n);assert(!ns.empty());
 U hi=*std::max_element(ns.begin(),ns.end()),R=0;while((R+1)*(R+1)<=hi)++R;
 std::vector<uint8_t> composite(R/2+1);std::vector<U> ps{2};
 for(U p=3;p<=R;p+=2)if(!composite[p/2]){ps.push_back(p);if(p*p<=R)for(U z=p*p;z<=R;z+=2*p)composite[z/2]=1;}
 for(U n:ns){std::vector<U> f{0,1,1},c{1,1};while(f.back()<=n)f.push_back(f[f.size()-1]+f[f.size()-2]);while(c.back()<=n){U t=c.size()-1;c.push_back(W(c.back())*(4*t+2)/(t+2));}
  U total=0,prime=0,trial=0;std::set<U> distinct;
  for(unsigned s=2;s<f.size();++s)for(unsigned t=1;t<c.size();++t){if(f[s]+c[t]+3>n)continue;U p=n-f[s]-c[t];++total;U factor=0;for(U q:ps){if(q*q>p)break;++trial;if(p%q==0){factor=q;break;}}if(!factor){assert(p%2==1);++prime;distinct.insert(p);std::cout<<"prime "<<n<<" "<<s<<" "<<t<<" "<<p<<"\n";}else std::cout<<"factor "<<n<<" "<<s<<" "<<t<<" "<<p<<" "<<factor<<"\n";}
  std::cout<<"summary "<<n<<" "<<total<<" "<<prime<<" "<<distinct.size()<<" "<<trial<<"\n";
 }
}
