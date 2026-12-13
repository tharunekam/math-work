// Independent finite positivity checker.  Direct integer sieve on small-shift residuals;
// exact trial division fallback on all registered indexed shifts, no probable primes.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
#include <cmath>
using U=uint64_t; using W=__uint128_t;
struct Shift{U z;unsigned s,t;};
W choose(unsigned n,unsigned k){W b=1;for(unsigned i=1;i<=k;i++)b=b*(n-k+i)/i;return b;}
int main(int argc,char**argv){assert(argc==3);U lo=std::stoull(argv[1]),count=std::stoull(argv[2]),hi=lo+count-1;assert(lo>1000003&&count>0&&hi<100000000000000000ULL);
 std::vector<Shift> sh;std::vector<U> f,c;U a=0,b=1;for(unsigned s=0;a<=hi-3;s++){if(s>=2)f.push_back(a);U tmp=a+b;a=b;b=tmp;}
 for(unsigned t=1;;t++){W v=choose(2*t,t)/(t+1);if(v>hi-3)break;c.push_back(U(v));}
 for(unsigned s=0;s<f.size();s++)for(unsigned t=0;t<c.size();t++)if(f[s]+c[t]<=hi-3)sh.push_back({f[s]+c[t],s+2,t+1});
 std::sort(sh.begin(),sh.end(),[](Shift x,Shift y){return x.z<y.z;});
 sh.erase(std::unique(sh.begin(),sh.end(),[](Shift x,Shift y){return x.z==y.z;}),sh.end());
 U lim=std::sqrt((long double)hi);while((lim+1)*(lim+1)<=hi)++lim;while(lim*lim>hi)--lim;
 std::vector<uint8_t> base(lim+1);std::vector<U> primes;for(U p=2;p<=lim;p++)if(!base[p]){primes.push_back(p);if(p*p<=lim)for(U j=p*p;j<=lim;j+=p)base[j]=1;}
 std::vector<Shift> small[2];for(auto s:sh)if(s.z<=1000000)small[s.z%2].push_back(s);
 U l=lo-1000000,r=hi-2;std::vector<uint8_t> comp(r-l+1);
 for(U p:primes){if(p*p>r)break;U v=std::max(p*p,((l+p-1)/p)*p);for(;v<=r;v+=p)comp[v-l]=1;}
 U fast=0,fallback=0,trials=0,zero=0;FILE*out=fopen("witness.tsv","w");assert(out);
 for(U n=lo;n<=hi;n++){
  Shift w{0,0,0};for(auto s:small[1-n%2])if(!comp[n-s.z-l]){w=s;fast++;break;}
  if(!w.z){fallback++;for(auto s:sh){if(s.z>n-3)break;U p=n-s.z;if(!(p%2))continue;bool ok=true;for(U q:primes){if(q*q>p)break;trials++;if(p%q==0){ok=false;break;}}if(ok){w=s;break;}}}
  if(!w.z){zero++;fprintf(out,"%llu\t0\t0\t0\n",(unsigned long long)n);}else{assert(w.s>=2&&w.t>=1&&f[w.s-2]+c[w.t-1]==w.z&&(n-w.z)%2&&n-w.z>=3);fprintf(out,"%llu\t%u\t%u\t%llu\n",(unsigned long long)n,w.s,w.t,(unsigned long long)(n-w.z));}
 }
 fclose(out);std::cout<<"interval "<<lo<<" "<<hi<<" N "<<count<<" distinct_shifts "<<sh.size()<<" small_even "<<small[0].size()<<" small_odd "<<small[1].size()<<" base_primes "<<primes.size()<<" fast "<<fast<<" fallback "<<fallback<<" trial_divisions "<<trials<<" zero "<<zero<<"\n";return zero?1:0;
}
