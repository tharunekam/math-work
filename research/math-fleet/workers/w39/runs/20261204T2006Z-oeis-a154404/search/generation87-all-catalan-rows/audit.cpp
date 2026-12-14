#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using U=uint64_t;using W=__uint128_t;
std::pair<U,U> fib(U n){if(!n)return {0,1};auto [a,b]=fib(n/2);U c=a*(2*b-a),d=a*a+b*b;return n%2?std::pair<U,U>{d,c+d}:std::pair<U,U>{c,d};}
// Trial division through sqrt for every odd residual; no Miller-Rabin.
int main(int argc,char**argv){assert(argc==2);std::ifstream file(argv[1]);assert(file);std::string l;U nmax=50025514999808ULL,root=std::sqrt((long double)nmax);while((root+1)*(root+1)<=nmax)++root;while(root*root>nmax)--root;std::vector<bool> sieve(root+1,true);sieve[0]=sieve[1]=false;for(U p=2;p*p<=root;++p)if(sieve[p])for(U j=p*p;j<=root;j+=p)sieve[j]=false;std::vector<U> primes;for(U p=2;p<=root;++p)if(sieve[p])primes.push_back(p);
U total=0,divisions=0,eligible=0,odd=0,totalix=0,totalrows=0,minrow=99,minix=99;while(std::getline(file,l)){std::istringstream in(l);std::string label,item;U n,pre,fr,di,ix,mask;assert(in>>label>>n>>pre>>fr>>di>>ix>>mask);assert(label=="candidate"&&n<=nmax);std::vector<std::string> expected,actual;while(in>>item)expected.push_back(item);std::set<U> rows,prefix,residuals;U actualmask=0,pairs=0;
for(U t=1;t<100;++t){W b=1;for(U i=1;i<=t;++i)b=b*(t+i)/i;W cat=b/(t+1);if(cat+4>n)break;for(U s=2;s<100;++s){U f=fib(s).first;if(W(f)+cat+3>n)break;++pairs;U p=n-f-U(cat);if(!(p&1))continue;++odd;bool prime=true;for(U q:primes){if(q>p/q)break;++divisions;if(p%q==0){prime=false;break;}}if(prime){actual.push_back(std::to_string(t)+":"+std::to_string(s));rows.insert(t);if(f<=16777216)prefix.insert(t);residuals.insert(p);actualmask|=1ULL<<t;}}}
assert(actual==expected&&rows.size()==fr&&prefix.size()==pre&&residuals.size()==di&&actual.size()==ix&&actualmask==mask&&pairs==1715);eligible+=pairs;++total;totalix+=ix;totalrows+=fr;minrow=std::min(minrow,fr);minix=std::min(minix,ix);std::cout<<n<<" "<<pairs<<" "<<fr<<" "<<ix<<" "<<di<<"\n";}
std::cout<<"summary "<<total<<" "<<eligible<<" "<<odd<<" "<<divisions<<" "<<totalrows<<" "<<totalix<<" "<<minrow<<" "<<minix<<"\n";}
