#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using U=uint64_t;
int main(){constexpr U lo=50004294967297ULL, hi=50004831838208ULL, width=1ULL<<24; std::vector<U> f{1,2},c{1};while(f.back()+f[f.size()-2]<=hi-3)f.push_back(f.back()+f[f.size()-2]);for(U t=1;;++t){__uint128_t z=(__uint128_t)c.back()*2*(2*t+1);assert(z%(t+2)==0);z/=t+2;if(z>hi-3)break;c.push_back(z);}std::set<U> shifts;for(U a:f)for(U b:c)if(a+b<=hi-3)shifts.insert(a+b);std::vector<bool> sieve(7100001,true);std::vector<unsigned> p;for(unsigned i=2;i<sieve.size();++i)if(sieve[i]){p.push_back(i);if(U(i)*i<sieve.size())for(U j=U(i)*i;j<sieve.size();j+=i)sieve[j]=false;}assert(U(sieve.size())*sieve.size()>hi);for(std::string name:{"primary","independent"}){std::set<U> targets;U checked=0;std::vector<U> chunks(32);for(unsigned t=0;t<4;++t){std::ifstream in(name+"-fallback-"+std::to_string(t)+".tsv");assert(in);U n,d,q;while(in>>n>>d>>q){assert(n>=lo&&n<=hi&&targets.insert(n).second&&d+q==n&&q>=3&&(q&1)&&shifts.count(d));assert(((n-lo)/width)%4==t);for(U r:p){if(r*r>q)break;assert(q%r!=0);}++checked;++chunks[(n-lo)/width];}assert(in.eof());}std::ifstream log(name+".log");std::string line;std::getline(log,line);std::getline(log,line);U k,l,h,rep,miss,good,zero;for(U i=0;i<32;++i){assert(log>>k>>l>>h>>rep>>miss>>good>>zero);assert(k==i&&l==lo+i*width&&h==l+width-1&&rep==width&&miss==good&&good==chunks[i]&&!zero);}std::cout<<name<<" coverage=536870912 chunks=32 independently_trial_divided_fallbacks="<<checked<<" zeros=0\n";}}
