// W39 g12, derived from g11 independent.cpp (25781c46425eaf4d48fbe8ca6c47dd787ce3c010).
// Separate fast doubling/binomial inventory, linear base sieve, direct count to three.
#include <algorithm>
#include <cassert>
#include <boost/multiprecision/cpp_int.hpp>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <thread>
#include <vector>
using U=uint64_t;using Big=boost::multiprecision::cpp_int;
constexpr U LO=50013421772801ULL,N=1ULL<<29,HI=LO+N-1,W=1ULL<<26,BL=1ULL<<26,SH=1ULL<<24;
std::pair<Big,Big> fib(unsigned n){if(!n)return {0,1};auto [a,b]=fib(n/2);Big c=a*(2*b-a),d=a*a+b*b;if(n%2)return {d,c+d};return {c,d};}
Big cat(unsigned t){Big a=1;for(unsigned i=1;i<=t;++i){a*=t+i;assert(a%i==0);a/=i;}assert(a%(t+1)==0);return a/(t+1);}
bool prime(U n){if(n<3||n%2==0)return false;for(U q:{3,5,7,11,13,17,19,23,29,31,37})if(n%q==0)return n==q;auto mul=[&](U a,U b){return U((__uint128_t)a*b%n);};U d=n-1;unsigned k=0;while(d%2==0){d/=2;++k;}for(U q:{2,3,5,7,11,13,17,19,23,29,31,37}){U v=1;for(int bit=63-__builtin_clzll(d);bit>=0;--bit){v=mul(v,v);if((d>>bit)&1)v=mul(v,q);}if(v==1||v==n-1)continue;bool ok=false;for(unsigned j=1;j<k;++j){v=mul(v,v);if(v==n-1){ok=true;break;}}if(!ok)return false;}return true;}
template<class F>void par(F f){std::thread t[4];for(unsigned i=0;i<4;++i)t[i]=std::thread(f,i);for(auto& x:t)x.join();}
int main(){std::vector<U> f,c,h[2];for(unsigned s=2;;++s){Big a=fib(s).first;if(a>HI-3)break;f.push_back(a.convert_to<U>());}for(unsigned t=1;;++t){Big a=cat(t);if(a>HI-3)break;c.push_back(a.convert_to<U>());}for(U a:f)for(U b:c)if(a+b<=HI-3)h[(a+b)%2].push_back(a+b);for(auto& v:h){std::sort(v.begin(),v.end());v.erase(std::unique(v.begin(),v.end()),v.end());}
 unsigned root=1;while(U(root+1)*(root+1)<=HI)++root;std::vector<unsigned> least(root+1),p;for(unsigned i=2;i<=root;++i){if(!least[i]){least[i]=i;p.push_back(i);}for(unsigned q:p){if(q>least[i]||U(q)*i>root)break;least[q*i]=q;}}
 U fast[2];for(unsigned e=0;e<2;++e)fast[e]=std::upper_bound(h[e].begin(),h[e].end(),W)-h[e].begin();std::cout<<"lo="<<LO<<" hi="<<HI<<" N="<<N<<" window="<<W<<" base_primes="<<p.size()-1<<" fast_odd="<<fast[0]<<" fast_even="<<fast[1]<<" f="<<f.size()<<" c="<<c.size()<<" shifts="<<h[0].size()+h[1].size()<<'\n';std::ofstream out[4];for(unsigned t=0;t<4;++t)out[t].open("independent-fallback-"+std::to_string(t)+".tsv");U total=0,miss=0,low=0;
 for(U bi=0;bi<N/BL;++bi){U lo=LO+bi*BL,base=lo-W,sz=(BL+W)/2;assert(base>root&&base%2);std::vector<unsigned char> table(sz,1);par([&](unsigned t){U a=sz*t/4,b=sz*(t+1)/4,from=base+2*a;for(unsigned q:p){if(q==2)continue;U r=from%q,first=from+(r?q-r:0);if(first%2==0)first+=q;for(U j=(first-base)/2;j<b;j+=q)table[j]=0;}});
 struct R{U miss=0,good=0,low=0;};std::vector<R> z(BL/SH);par([&](unsigned t){for(U k=t;k<z.size();k+=4)for(U n=lo+k*SH;n<lo+(k+1)*SH;++n){unsigned e=1-n%2;const auto& v=h[e];U idx=0,found=0,ds[3]={};for(;idx<fast[e];++idx){U q=n-v[idx];assert(q>=base&&q%2==1);if(table[(q-base)/2]){ds[found++]=v[idx];if(found==3)break;}}if(found==3)continue;++z[k].miss;for(idx=fast[e];idx<v.size()&&v[idx]<=n-3;++idx)if(prime(n-v[idx])){ds[found++]=v[idx];if(found==3)break;}out[t]<<n<<'\t'<<found;for(U i=0;i<found;++i)out[t]<<'\t'<<ds[i];out[t]<<'\n';if(found==3)++z[k].good;else ++z[k].low;}});
 for(U k=0;k<z.size();++k){auto r=z[k];assert(r.miss==r.good+r.low);total+=SH-r.low;miss+=r.miss;low+=r.low;std::cout<<bi*z.size()+k<<'\t'<<lo+k*SH<<'\t'<<lo+(k+1)*SH-1<<'\t'<<SH-r.low<<'\t'<<r.miss<<'\t'<<r.good<<'\t'<<r.low<<'\n';}for(auto& v:out){v.flush();assert(v.good());}std::cout<<std::flush;}
 for(auto& v:out){v.close();assert(v.good());}std::cout<<"three_or_more="<<total<<" fallback="<<miss<<" low="<<low<<'\n';return low?2:0;}
