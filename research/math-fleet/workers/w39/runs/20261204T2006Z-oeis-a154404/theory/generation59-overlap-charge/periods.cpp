#include <iostream>
#include <vector>
#include <utility>
#include <algorithm>
using U=unsigned long long;
std::pair<U,U> fib(unsigned n,U p){if(!n)return {0,1};auto [a,b]=fib(n/2,p);U c=a*((2*b+p-a)%p)%p,d=(a*a+b*b)%p;return n%2?std::pair<U,U>{d,(c+d)%p}:std::pair<U,U>{c,d};}
int main(){constexpr int MAX=10000000;std::vector<bool>s(MAX+1,true);s[0]=s[1]=false;for(int p=2;p*p<=MAX;p++)if(s[p])for(int j=p*p;j<=MAX;j+=p)s[j]=false;for(unsigned p=3;p<=MAX;p++)if(s[p]){if(fib(60060,p)!=std::pair<U,U>{0,1})continue;unsigned d=60060;for(unsigned q:{2,3,5,7,11,13})while(d%q==0&&fib(d/q,p)==std::pair<U,U>{0,1})d/=q;std::vector<unsigned>q;for(unsigned a:{5,7,11,13})if(d%a==0)q.push_back(a);if(q==std::vector<unsigned>{7,13}||q==std::vector<unsigned>{11,13}||q==std::vector<unsigned>{7,11,13}){std::cout<<p<<' '<<d;for(auto a:q)std::cout<<' '<<a;std::cout<<'\n';}}}
