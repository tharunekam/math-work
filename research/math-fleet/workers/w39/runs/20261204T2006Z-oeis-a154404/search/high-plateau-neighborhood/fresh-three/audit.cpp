// Independent audit of every stored witness, with separate shift construction
// and the first twelve prime bases (Sorenson-Webster, Math. Comp. 2017).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <thread>
#include <vector>
using U=uint64_t; using W=__uint128_t;
constexpr U lo=3113727294629421ULL,hi=3416454622906710ULL,step=223092870ULL;
constexpr std::array<U,4> start={3113727481130245ULL,3113727306535825ULL,3113727452573815ULL,3113727308366665ULL};
constexpr std::array<U,4> residue={216181945,41587525,187625515,43418365};
constexpr std::array<U,4> end={3416454466541095ULL,3416454515039545ULL,3416454437984665ULL,3416454516870385ULL};
constexpr std::array<U,4> count={1356956,1356957,1356956,1356957};
U square(U x,U n){return W(x)*x%n;}
U modpow(U a,U e,U n){U x=1;for(int j=63-__builtin_clzll(e);j>=0;--j){x=square(x,n);if((e>>j)&1)x=W(x)*a%n;}return x;}
bool isprime(U n){
  if(n<3||!(n&1))return false;
  U d=n-1;unsigned s=__builtin_ctzll(d);d>>=s;
  for(U p:{2,3,5,7,11,13,17,19,23,29,31,37}){
    if(n==p)return true;if(n%p==0)return false;
    U x=modpow(p,d,n);if(x==1||x==n-1)continue;
    unsigned j=1;for(;j<s;++j){x=square(x,n);if(x==n-1)break;if(x==1)return false;}
    if(j==s)return false;
  }return true;
}
std::vector<U> independent_shifts(){
  std::set<U> result;std::vector<U> f,c;
  U a=1,b=2;while(a<=hi){f.push_back(a);U v=a+b;a=b;b=v;}
  for(U t=1;;++t){W bc=1;for(U k=1;k<=t;++k){W top=bc*(t+k);assert(top%k==0);bc=top/k;}assert(bc%(t+1)==0);W cat=bc/(t+1);if(cat>hi)break;c.push_back(U(cat));}
  for(U x:f)for(U y:c)if(x+y<=hi-3){assert(x+y<=lo-3);result.insert(x+y);}
  std::vector<U> shifts(result.begin(),result.end());assert(shifts.size()==2137);
  std::ifstream saved("shifts.txt");for(U h:shifts){U k;assert(saved>>k);assert(k==h);}U extra;assert(!(saved>>extra));return shifts;
}
void audit(unsigned j,const std::vector<U>&h){
  assert(start[j]%step==residue[j]&&start[j]>=lo&&start[j]-step<lo);
  assert(end[j]%step==residue[j]&&end[j]<=hi&&end[j]+step>hi);
  assert((end[j]-start[j])/step+1==count[j]);
  std::ifstream f("phase"+std::to_string(j)+".u16",std::ios::binary);assert(f);
  U verified=0,targets=0;
  for(U n=start[j];n<=end[j];n+=step){
    unsigned char raw[6];assert(f.read(reinterpret_cast<char*>(raw),6));
    unsigned a=raw[0]+256*raw[1],b=raw[2]+256*raw[3],c=raw[4]+256*raw[5];
    assert(a<b&&b<c&&c<h.size());
    for(unsigned id:{a,b,c}){assert(h[id]+3<=n);assert(isprime(n-h[id]));++verified;}
    ++targets;
  }
  assert(f.peek()==EOF);assert(targets==count[j]&&verified==3*targets);
  std::ofstream out("phase"+std::to_string(j)+".audit");out<<"phase="<<j<<" targets="<<targets<<" verified_distinct_prime_witnesses="<<verified<<" result=PASS\n";out.close();assert(out);
}
int main(){assert(std::set<U>(residue.begin(),residue.end()).size()==4);auto h=independent_shifts();std::vector<std::thread> jobs;for(unsigned j=0;j<4;++j)jobs.emplace_back(audit,j,std::cref(h));for(auto&j:jobs)j.join();for(unsigned j=0;j<4;++j){std::ifstream f("phase"+std::to_string(j)+".audit");std::cout<<f.rdbuf();}}
