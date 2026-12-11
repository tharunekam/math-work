// W39 g64: independent direct shift sieve; adapted from immutable g63 direct.cpp.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
using U=uint64_t;using W=__uint128_t;
W choose(unsigned n,unsigned k){W b=1;for(unsigned i=1;i<=k;i++)b=b*(n-k+i)/i;return b;}
int main(int argc,char**argv){assert(argc==3);U START=std::stoull(argv[1]),COUNT=std::stoull(argv[2]),END=START+COUNT-1;assert(COUNT>0&&END<100000000000000000ULL);
 std::vector<U> f,c,sh;U a=0,b=1;for(unsigned s=0;a<=END-3;s++){if(s>=2)f.push_back(a);U u=a+b;a=b;b=u;}
 for(unsigned t=1;;t++){W v=choose(2*t,t)/(t+1);if(v>END-3)break;c.push_back(U(v));}
 for(U x:f)for(U y:c)if(x+y<=END-3)sh.push_back(x+y);
 std::sort(sh.begin(),sh.end());std::vector<U> z;std::vector<unsigned> mult;for(U v:sh){if(z.empty()||z.back()!=v){z.push_back(v);mult.push_back(1);}else mult.back()++;}
 U lim=0;while((lim+1)*(lim+1)<=END)++lim;
 std::vector<unsigned> least(lim+1),ps;for(unsigned i=2;i<=lim;i++){if(!least[i]){least[i]=i;ps.push_back(i);}for(U p:ps){if(p>least[i]||p*i>lim)break;least[p*i]=p;}}
 std::vector<unsigned> cnt(COUNT),idx(COUNT);U cell=0,occ=0,total=0;unsigned mind=65535,mini=65535;
 for(size_t j=0;j<z.size();j++){U h=z[j],first=START>h+3?START-h:3,last=END-h;first+=(first%2==0);if(first>last)continue;
  size_t len=(last-first)/2+1;std::vector<bool> composite(len);cell+=len;
  for(U p:ps){if(p==2)continue;if(p*p>last)break;U rem=first%p,offset=rem?p-rem:0;U v=first+offset;if(!(v%2))v+=p;if(v<p*p)v=p*p;for(U r=(v-first)/2;r<len;r+=p)composite[r]=true;}
  for(size_t k=0;k<len;k++)if(!composite[k]){size_t i=first+2*k+h-START;cnt[i]++;idx[i]+=mult[j];}
 }
 for(size_t i=0;i<COUNT;i++){occ+=cnt[i];total+=idx[i];mind=std::min(mind,cnt[i]);mini=std::min(mini,idx[i]);}
 FILE*out=fopen("direct.tsv","w");assert(out);for(size_t i=0;i<COUNT;i++)fprintf(out,"%llu\t%u\t%u\n",(unsigned long long)(START+i),cnt[i],idx[i]);fclose(out);
 std::cout<<"interval "<<START<<" "<<END<<" N "<<COUNT<<" fib "<<f.size()<<" cat "<<c.size()<<" shifts "<<z.size()<<" base_primes "<<ps.size()<<" shift_cells "<<cell<<" occurrences "<<occ<<" indexed "<<total<<" min_distinct "<<mind<<" min_indexed "<<mini<<"\n";
 for(size_t i=0;i<COUNT;i++)if(idx[i]==mini||cnt[i]==mind)std::cout<<"min "<<START+i<<" "<<cnt[i]<<" "<<idx[i]<<"\n";
}
