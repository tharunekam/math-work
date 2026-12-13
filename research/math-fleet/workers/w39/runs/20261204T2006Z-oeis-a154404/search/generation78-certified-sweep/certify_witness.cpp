// Independent certificate checker: linear base-prime sieve, odd residual bit sieve,
// and complete trial division for residuals outside the segment. No primality oracle.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
using U=unsigned long long; using W=__uint128_t;
int main(int argc,char**argv){assert(argc==4);U lo=std::stoull(argv[1]),count=std::stoull(argv[2]),hi=lo+count-1;assert(lo>1000003&&count>0&&hi<100000000000000000ULL);
 std::vector<U> f{0,1},c{1};while(f.back()<=hi){f.push_back(f.back()+f[f.size()-2]);}for(U i=0;c.back()<=hi;i++)c.push_back(W(c.back())*(4*i+2)/(i+2));
 U lim=0;while((lim+1)*(lim+1)<=hi)++lim;
 std::vector<unsigned> lp(lim+1),primes;for(unsigned i=2;i<=lim;i++){if(!lp[i]){lp[i]=i;primes.push_back(i);}for(U p:primes){if(p>lp[i]||p*i>lim)break;lp[p*i]=p;}}
 U l=(lo-1000000)|1,r=hi-2;assert(l<=r);std::vector<bool> composite((r-l)/2+1);
 for(U p:primes){if(p==2)continue;if(p*p>r)break;U rem=l%p;U v=l+(rem?p-rem:0);if(v%2==0)v+=p;v=std::max(v,p*p);for(U i=(v-l)/2;i<composite.size();i+=p)composite[i]=true;}
 FILE*in=fopen(argv[3],"r");assert(in);U within=0,outside=0,divisions=0,least=hi;for(U i=0;i<count;i++){U n,p;unsigned s,t;assert(fscanf(in,"%llu%u%u%llu",&n,&s,&t,&p)==4);assert(n==lo+i&&s>=2&&s<f.size()&&t>=1&&t<c.size()&&p>=3&&p%2&&W(p)+f[s]+c[t]==n);
 if(p>=l&&p<=r){assert(!composite[(p-l)/2]);within++;}else{outside++;for(U q:primes){if(q*q>p)break;divisions++;assert(p%q!=0);}}
 least=std::min(least,p);
 } U extra;assert(fscanf(in,"%llu",&extra)==EOF);fclose(in);std::cout<<"certified "<<count<<" lower "<<lo<<" upper "<<hi<<" segment "<<within<<" outside "<<outside<<" trial_divisions "<<divisions<<" base_primes "<<primes.size()<<" min_prime "<<least<<"\n";
}
