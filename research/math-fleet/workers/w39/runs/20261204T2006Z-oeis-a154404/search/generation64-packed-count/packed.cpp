// W39 g64: odd-residual interval union, packed prime bits, bit-sliced exact counts.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <vector>
using U=uint64_t;using W=__uint128_t;
struct Shift{U z,l,r;unsigned mult;};
struct Bits{
 size_t n,words; std::vector<std::vector<U>> d,a;
 Bits(size_t n_,unsigned planes):n(n_),words((n+63)/64),d(planes,std::vector<U>(words)),a(planes,std::vector<U>(words)){}
 static void inc(std::vector<std::vector<U>>& b,size_t i,U x,unsigned level=0){while(x){assert(level<b.size()&&i<b[level].size());U y=b[level][i]&x;b[level][i]^=x;x=y;++level;}}
 void add(size_t off,U x,unsigned k){if(!x)return;size_t i=off/64;unsigned s=off%64;U lo=x<<s,hi=s?x>>(64-s):0;assert(i<words);inc(d,i,lo);for(unsigned p=0;k;p++,k>>=1)if(k&1){inc(a,i,lo,p);if(hi)inc(a,i+1,hi,p);}if(hi)inc(d,i+1,hi);}
 unsigned get(const std::vector<std::vector<U>>& b,size_t i)const{unsigned v=0;for(unsigned j=0;j<b.size();j++)v|=unsigned((b[j][i/64]>>(i%64))&1)<<j;return v;}
};
int main(int argc,char**argv){assert(argc==3);U LO=std::stoull(argv[1]),N=std::stoull(argv[2]),HI=LO+N-1;assert(N>0&&HI<100000000000000000ULL);std::vector<U> f{1,2},c{1};while(f.back()+f[f.size()-2]<=HI-3)f.push_back(f.back()+f[f.size()-2]);
 for(U t=1;;t++){W x=W(c.back())*(4*t+2)/(t+2);if(x>HI-3)break;c.push_back(U(x));}
 std::map<U,unsigned> inv;for(U x:f)for(U y:c)if(x+y<=HI-3)inv[x+y]++;
 std::vector<Shift> sh;unsigned pairs=0,planes=1;for(auto [z,k]:inv){sh.push_back({z,LO>z+3?LO-z:3,HI-z,k});pairs+=k;}while((1ULL<<planes)<=pairs)planes++;
 std::sort(sh.begin(),sh.end(),[](Shift a,Shift b){return a.l<b.l;});
 U bound=std::sqrt((long double)HI);while((bound+1)*(bound+1)<=HI)bound++;while(bound*bound>HI)bound--;
 std::vector<bool> comp(bound+1);std::vector<unsigned> ps;for(U p=2;p<=bound;p++)if(!comp[p]){ps.push_back(p);if(p*p<=bound)for(U j=p*p;j<=bound;j+=p)comp[j]=true;}
 Bits b0((N+1)/2,planes),b1(N/2,planes);U groups=0,cells=0,blocks=0,occ=0,triples=0;unsigned md=65535,ma=65535;
 for(size_t i=0;i<sh.size();){size_t j=i+1;U l=sh[i].l,r=sh[i].r;while(j<sh.size()&&sh[j].l<=r+1){r=std::max(r,sh[j].r);j++;}l|=1;if(l>r){i=j;continue;}size_t len=(r-l)/2+1;std::vector<U> live((len+63)/64+1,~U(0));live.back()=0;if(len%64)live[live.size()-2]&=(U(1)<<(len%64))-1;groups++;cells+=len;
  for(U p:ps){if(p==2)continue;if(p*p>r)break;U s=std::max(p*p,((l+p-1)/p)*p);if(!(s&1))s+=p;for(U v=s;v<=r;v+=2*p){U t=(v-l)/2;live[t/64]&=~(U(1)<<(t%64));}}
  for(size_t k=i;k<j;k++){auto [z,aa,bb,m]=sh[k];U a=aa|1;if(a>bb)continue;size_t count=(bb-a)/2+1,src=(a-l)/2,off=a+z-LO;Bits& b=(off%2?b1:b0);off/=2;assert(off+count<=b.n&&src+count<=len);
   for(size_t t=0;t<count;t+=64){size_t u=src+t;unsigned s=u%64;U x=live[u/64]>>s;if(s)x|=live[u/64+1]<<(64-s);size_t rem=count-t;if(rem<64)x&=(U(1)<<rem)-1;b.add(off+t,x,m);blocks++;}
  }i=j;
 }
 FILE*out=fopen("packed.tsv","w");assert(out);std::vector<std::pair<U,std::pair<unsigned,unsigned>>> mins;for(size_t i=0;i<N;i++){Bits& b=(i%2?b1:b0);unsigned d=b.get(b.d,i/2),a=b.get(b.a,i/2);assert(d<=a&&a<=pairs);occ+=d;triples+=a;md=std::min(md,d);ma=std::min(ma,a);fprintf(out,"%llu\t%u\t%u\n",(unsigned long long)(LO+i),d,a);}fclose(out);
 std::cout<<"interval "<<LO<<" "<<HI<<" N "<<N<<" fib "<<f.size()<<" cat "<<c.size()<<" shifts "<<inv.size()<<" pairs "<<pairs<<" base_primes "<<ps.size()<<" merged_groups "<<groups<<" odd_cells "<<cells<<" packed_blocks "<<blocks<<" occurrences "<<occ<<" indexed "<<triples<<" min_distinct "<<md<<" min_indexed "<<ma<<"\n";
 for(size_t i=0;i<N;i++){Bits& b=(i%2?b1:b0);unsigned d=b.get(b.d,i/2),a=b.get(b.a,i/2);if(d==md||a==ma)std::cout<<"min "<<LO+i<<" "<<d<<" "<<a<<"\n";}
}
