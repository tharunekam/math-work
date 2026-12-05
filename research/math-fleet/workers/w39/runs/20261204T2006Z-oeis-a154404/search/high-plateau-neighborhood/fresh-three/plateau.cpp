// Fresh four CRT-neighbour progressions from scout-result.json; exact 64-bit MR.
// Registered indices F_s (s>=2), C_t (t>=1), residual odd prime >=3.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <thread>
#include <vector>
using U=uint64_t; using W=__uint128_t;
constexpr U L=3113727294629421ULL,H=3416454622906710ULL,M=223092870ULL;
constexpr std::array<U,4> R={216181945,41587525,187625515,43418365};
constexpr std::array<U,4> EXPECT={1356956,1356957,1356956,1356957};
constexpr std::array<size_t,4> EXPECTUNIT={160,161,177,179};
constexpr int LIM=313,K=3;
U mul(U a,U b,U n){return (W(a)*b)%n;}
U pw(U a,U d,U n){U r=1;for(;d;d>>=1,a=mul(a,a,n))if(d&1)r=mul(r,a,n);return r;}
bool prime(U n){
  if(n<3||n%2==0)return false;
  U d=n-1;unsigned e=0;while(d%2==0){d/=2;++e;}
  for(U a:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}){
    if(a%n==0)continue;
    U x=pw(a%n,d,n);if(x==1||x==n-1)continue;
    bool hit=false;for(unsigned j=1;j<e;++j){x=mul(x,x,n);if(x==n-1){hit=true;break;}}
    if(!hit)return false;
  }
  return true;
}
std::vector<U> shifts(){
  std::vector<U> f={0,1},c={1};while(f.back()<=H)f.push_back(f.back()+f[f.size()-2]);
  for(U t=0;c.back()<=H;++t){W v=W(c.back())*(4*t+2);assert(v%(t+2)==0);c.push_back(U(v/(t+2)));}
  std::vector<U> a;for(size_t s=2;s<f.size();++s)for(size_t t=1;t<c.size();++t){U h=f[s]+c[t];if(h+3<=H){assert(h+3<=L);a.push_back(h);}}
  std::sort(a.begin(),a.end());a.erase(std::unique(a.begin(),a.end()),a.end());assert(a.size()==2137);return a;
}
using Mask=std::array<U,3>;
struct Sieve{unsigned p,k;std::vector<Mask> good;};
void search(unsigned j,const std::vector<U>&h){
  U r=R[j],first=L+(r+M-L%M)%M,N=(H-first)/M+1;assert(N==EXPECT[j]);
  assert(first-h.back()>LIM); // excludes every equality to a screening prime
  std::vector<unsigned> ids;for(unsigned i=0;i<h.size();++i)if(std::gcd(first-h[i],M)==1)ids.push_back(i);
  assert(ids.size()==EXPECTUNIT[j]);Mask initial={0,0,0};for(unsigned i=0;i<ids.size();++i)initial[i/64]|=U(1)<<(i%64);
  std::vector<Sieve> ss;
  for(unsigned q=29;q<=LIM;++q){bool is=true;for(unsigned p=2;p*p<=q;++p)if(q%p==0){is=false;break;}if(!is)continue;
    Sieve s{q,0,std::vector<Mask>(q,initial)};
    // k=0,...,q-1 represents the target first+k*M. Clear exactly divisible residuals.
    for(unsigned k=0;k<q;++k)for(unsigned i=0;i<ids.size();++i)if((first+U(k)*M-h[ids[i]])%q==0)s.good[k][i/64]&=~(U(1)<<(i%64));
    ss.push_back(std::move(s));
  }
  std::string tag="phase"+std::to_string(j);std::ofstream raw(tag+".u16",std::ios::binary),low(tag+".low.tsv");assert(raw&&low);
  std::array<U,K+1> hist={};U tests=0;
  for(U k=0,n=first;k<N;++k,n+=M){
    Mask mask=initial;for(auto&s:ss){auto m=s.good[s.k];for(unsigned i=0;i<3;++i)mask[i]&=m[i];if(++s.k==s.p)s.k=0;}
    std::array<unsigned,K> found;found.fill(65535);unsigned count=0;
    for(unsigned w=0;w<3&&count<K;++w){U b=mask[w];while(b&&count<K){unsigned i=w*64+__builtin_ctzll(b);b&=b-1;unsigned a=ids[i];++tests;if(prime(n-h[a]))found[count++]=a;}}
    ++hist[count];for(unsigned a:found){raw.put(char(a&255));raw.put(char(a>>8));}
    if(count<K){low<<n<<'\t'<<count;for(unsigned i=0;i<count;++i)low<<'\t'<<h[found[i]];low<<'\n';}
  }
  raw.close();low.close();assert(raw&&low);
  std::ofstream out(tag+".summary");out<<"phase="<<j<<" residue="<<r<<" first="<<first<<" last="<<first+(N-1)*M<<" targets="<<N<<" unit_shifts="<<ids.size()<<" MR_calls="<<tests<<" histogram=";for(U x:hist)out<<x<<",";out<<"\n";out.close();assert(out);
}
int main(){auto h=shifts();std::ofstream out("shifts.txt");for(U v:h)out<<v<<'\n';out.close();assert(out);std::vector<std::thread> jobs;for(unsigned j=0;j<4;++j)jobs.emplace_back(search,j,std::cref(h));for(auto&j:jobs)j.join();for(unsigned j=0;j<4;++j){std::ifstream f("phase"+std::to_string(j)+".summary");std::cout<<f.rdbuf();}}
