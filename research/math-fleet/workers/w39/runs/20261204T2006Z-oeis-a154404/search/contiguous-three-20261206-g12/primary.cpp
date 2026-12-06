// W39 g12, derived from g11 primary.cpp (362911abcca6f0a88b44f398b963053c33cdb740).
// New disjoint range: certify three DISTINCT prime summands, not just one.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <thread>
#include <vector>
using U=uint64_t;using B=__uint128_t;
constexpr U LO=50013421772801ULL,N=1ULL<<29,HI=LO+N-1,W=1ULL<<27,BL=1ULL<<27,SH=1ULL<<24;
static_assert(LO%2&&N%BL==0&&BL%SH==0);
U powm(U a,U d,U n){U r=1;for(;d;d>>=1,a=B(a)*a%n)if(d&1)r=B(r)*a%n;return r;}
bool prime(U n){if(n<3||!(n&1))return false;for(U q:{3,5,7,11,13,17,19,23,29,31,37})if(n%q==0)return n==q;U d=n-1;unsigned k=0;while(!(d&1)){d>>=1;++k;}for(U a:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}){if(!(a%n))continue;U x=powm(a%n,d,n);if(x==1||x==n-1)continue;bool ok=false;for(unsigned j=1;j<k;++j){x=B(x)*x%n;if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
template<class F>void par(F f){std::thread t[4];for(unsigned i=0;i<4;++i)t[i]=std::thread(f,i);for(auto& x:t)x.join();}
int main(){std::vector<U> f,c,h,p;for(U a=1,b=2;a<=HI-3;){f.push_back(a);U z=a+b;a=b;b=z;}for(U t=1,v=1;v<=HI-3;++t){c.push_back(v);B z=B(v)*2*(2*t+1);assert(z%(t+2)==0);z/=t+2;if(z>HI-3)break;v=z;}for(U a:f)for(U b:c)if(a+b<=HI-3)h.push_back(a+b);std::sort(h.begin(),h.end());h.erase(std::unique(h.begin(),h.end()),h.end());U root=std::sqrt((long double)HI);while((root+1)*(root+1)<=HI)++root;while(root*root>HI)--root;std::vector<bool> s(root+1,true);for(U q=2;q<=root;++q)if(s[q]){if(q>2)p.push_back(q);if(q*q<=root)for(U j=q*q;j<=root;j+=q)s[j]=false;}
 U fast[2]={};for(U d:h)if(d<=W)++fast[d&1];std::cout<<"lo="<<LO<<" hi="<<HI<<" N="<<N<<" window="<<W<<" base_primes="<<p.size()<<" fast_odd="<<fast[0]<<" fast_even="<<fast[1]<<" f="<<f.size()<<" c="<<c.size()<<" shifts="<<h.size()<<'\n';std::ofstream out[4];for(unsigned t=0;t<4;++t)out[t].open("primary-fallback-"+std::to_string(t)+".tsv");U total=0,miss=0,low=0;
 for(U bi=0;bi<N/BL;++bi){U lo=LO+bi*BL,base=lo-W,sz=(BL+W)/2;assert(base>root&&base%2&&sz%256==0);std::vector<U> bits(sz/64+1,~0ULL);par([&](unsigned t){U a=sz*t/4,b=sz*(t+1)/4,from=base+2*a;for(U q:p){U m=(from+q-1)/q*q;if(!(m&1))m+=q;for(U j=(m-base)/2;j<b;j+=q)bits[j/64]&=~(1ULL<<(j%64));}});
 std::vector<U> cov[2][3];for(auto& e:cov)for(auto& v:e)v.resize(BL/128);par([&](unsigned t){for(U d:h){if(d>W)break;unsigned e=d&1;U st=(lo+e-d-base)/2;assert(base+2*st==lo+e-d);U q=st/64,r=st%64;auto& v=cov[e];for(U j=v[0].size()*t/4;j<v[0].size()*(t+1)/4;++j){U x=r?(bits[q+j]>>r)|(bits[q+j+1]<<(64-r)):bits[q+j];v[2][j]|=v[1][j]&x;v[1][j]|=v[0][j]&x;v[0][j]|=x;}}});
 struct R{U miss=0,good=0,low=0;};std::vector<R> z(BL/SH);par([&](unsigned t){for(U k=t;k<z.size();k+=4)for(unsigned e=0;e<2;++e)for(U j=k*SH/128;j<(k+1)*SH/128;++j){U m=~cov[e][2][j];while(m){unsigned b=__builtin_ctzll(m);m&=m-1;++z[k].miss;U n=lo+2*(64*j+b)+e;std::vector<U> witness;for(U d:h){if(d>n-3)break;if((d&1)!=e)continue;U q=n-d;bool ok;if(d<=W){U idx=(q-base)/2;assert(idx<sz&&base+2*idx==q);ok=(bits[idx/64]>>(idx%64))&1;}else ok=prime(q);if(ok){witness.push_back(d);if(witness.size()==3)break;}}out[t]<<n<<'\t'<<witness.size();for(U d:witness)out[t]<<'\t'<<d;out[t]<<'\n';if(witness.size()==3)++z[k].good;else ++z[k].low;}}});
 for(U k=0;k<z.size();++k){auto r=z[k];assert(r.miss==r.good+r.low);total+=SH-r.low;miss+=r.miss;low+=r.low;std::cout<<bi*z.size()+k<<'\t'<<lo+k*SH<<'\t'<<lo+(k+1)*SH-1<<'\t'<<SH-r.low<<'\t'<<r.miss<<'\t'<<r.good<<'\t'<<r.low<<'\n';}std::cout<<std::flush;}
 for(auto& v:out){v.close();assert(v.good());}std::cout<<"three_or_more="<<total<<" fallback="<<miss<<" low="<<low<<'\n';return low?2:0;}
