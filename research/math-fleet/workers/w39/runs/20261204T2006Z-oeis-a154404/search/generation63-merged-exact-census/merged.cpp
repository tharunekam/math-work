// W39 g63: complete census by merged residual intervals, odd-only sieve.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <vector>
using U=uint64_t;using W=__uint128_t;
constexpr U LO=50014263779329ULL,N=1ULL<<20,HI=LO+N-1;
struct Shift{U z,l,r;unsigned mult;};
int main(){
 std::vector<U> f{1,2},c{1};while(f.back()+f[f.size()-2]<=HI-3)f.push_back(f.back()+f[f.size()-2]);
 for(U t=1;;t++){W x=W(c.back())*(4*t+2)/(t+2);if(x>HI-3)break;c.push_back(U(x));}
 std::map<U,unsigned> inv;for(U a:f)for(U b:c)if(a+b<=HI-3)inv[a+b]++;
 std::vector<Shift> sh;for(auto [z,k]:inv)sh.push_back({z,LO>z+3?LO-z:3,HI-z,k});
 std::sort(sh.begin(),sh.end(),[](Shift a,Shift b){return a.l<b.l;});
 U bound=std::sqrt((long double)HI);while((bound+1)*(bound+1)<=HI)bound++;while(bound*bound>HI)bound--;
 std::vector<bool> comp(bound+1);std::vector<unsigned> primes;for(U p=2;p<=bound;p++)if(!comp[p]){primes.push_back(p);if(p*p<=bound)for(U j=p*p;j<=bound;j+=p)comp[j]=true;}
 std::vector<uint16_t> distinct(N),indexed(N);U groups=0,odd_cells=0,occ=0,triples=0;unsigned min_d=65535,min_a=65535;
 for(size_t i=0;i<sh.size();){size_t j=i+1;U l=sh[i].l,r=sh[i].r;while(j<sh.size()&&sh[j].l<=r+1){r=std::max(r,sh[j].r);j++;}
  l|=1;size_t len=(r-l)/2+1;std::vector<uint8_t> live(len,1);groups++;odd_cells+=len;
  for(U p:primes){if(p==2)continue;if(p*p>r)break;U s=std::max(p*p,((l+p-1)/p)*p);if(!(s&1))s+=p;for(U v=s;v<=r;v+=2*p)live[(v-l)/2]=0;}
  for(size_t k=i;k<j;k++){auto [z,aa,bb,m]=sh[k];U a=aa|1;for(U p=a;p<=bb;p+=2){unsigned ok=live[(p-l)/2];size_t n=p+z-LO;distinct[n]+=ok;indexed[n]+=ok*m;}}
  i=j;
 }
 for(size_t i=0;i<N;i++){occ+=distinct[i];triples+=indexed[i];min_d=std::min(min_d,unsigned(distinct[i]));min_a=std::min(min_a,unsigned(indexed[i]));}
 FILE*out=fopen("merged.tsv","w");assert(out);for(size_t i=0;i<N;i++)fprintf(out,"%llu\t%u\t%u\n",(unsigned long long)(LO+i),unsigned(distinct[i]),unsigned(indexed[i]));fclose(out);
 std::cout<<"interval "<<LO<<" "<<HI<<" N "<<N<<" fib "<<f.size()<<" cat "<<c.size()<<" shifts "<<inv.size()<<" base_primes "<<primes.size()<<" merged_groups "<<groups<<" odd_cells "<<odd_cells<<" occurrences "<<occ<<" indexed "<<triples<<" min_distinct "<<min_d<<" min_indexed "<<min_a<<"\n";
 for(size_t i=0;i<N;i++)if(indexed[i]==min_a||distinct[i]==min_d)std::cout<<"min "<<LO+i<<" "<<distinct[i]<<" "<<indexed[i]<<"\n";
}
