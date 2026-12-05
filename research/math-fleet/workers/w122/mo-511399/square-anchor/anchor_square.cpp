#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
using Wide = __uint128_t;
struct Factor { Word kernel=1, prime=1; };
struct Progression { unsigned p,residue; };
struct Marks { unsigned count=0; std::array<unsigned,8> first{}; };

unsigned inverse(unsigned a,unsigned p) {
  long long r=p,s=a,u=0,v=1;
  while(s) { long long q=r/s; std::tie(r,s)=std::pair{s,r-q*s}; std::tie(u,v)=std::pair{v,u-q*v}; }
  return unsigned((u%p+p)%p);
}
int main(int argc,char**argv) {
  if(argc!=4) return 1;
  const unsigned low=std::stoul(argv[1]),high=std::stoul(argv[2]),limit=std::stoul(argv[3]);
  if(low<2 || low>high || high>=65536 || limit<2) return 2;
  const Word largest=(Word(high)*high-1)*limit+1;
  unsigned pmax=1; while(Word(pmax+1)*(pmax+1)<=largest) ++pmax;
  std::vector<bool> composite(pmax+1);std::vector<unsigned> primes;
  for(unsigned p=2;p<=pmax;++p) if(!composite[p]) {primes.push_back(p);for(Word n=Word(p)*p;n<=pmax;n+=p)composite[n]=true;}
  std::vector<std::vector<Progression>> records(high+1);
  for(unsigned r=low;r<=high;++r) {
    const Word a=Word(r)*r-1, bound=a*limit+1;
    for(unsigned p:primes) {if(Word(p)*p>bound) break;if(a%p) records[r].push_back({p,p-inverse(a%p,p)});}
  }
  std::unordered_map<Word,Marks> totals;
  const unsigned tile=512, stride=high+1;
  std::vector<Factor> factors(Word(tile)*stride);
  Word hits=0;
  for(unsigned start=2;start<=limit;start+=tile) {
    const unsigned length=std::min(tile,limit-start+1);
    for(unsigned r=low;r<=high;++r) {
      std::array<Word,tile> remaining; std::array<Factor,tile> local{};
      const Word a=Word(r)*r-1;
      for(unsigned i=0;i<length;++i)remaining[i]=1+a*(start+i);
      for(auto [p,res]:records[r]) {
        if(Word(p)*p>1+a*(start+length-1))break;
        unsigned i=(res+p-start%p)%p;
        for(;i<length;i+=p) {unsigned parity=0;do {remaining[i]/=p;parity^=1;} while(remaining[i]%p==0);if(parity) {local[i].kernel*=p;local[i].prime=p;}}
      }
      for(unsigned i=0;i<length;++i) {if(remaining[i]>1) {local[i].kernel*=remaining[i];local[i].prime=std::max(local[i].prime,remaining[i]);}factors[Word(i)*stride+r]=local[i];}
    }
    for(unsigned i=0;i<length;++i) {
      auto* row=factors.data()+Word(i)*stride;
      std::unordered_map<Word,unsigned> first;first.reserve(2*stride);
      std::vector<unsigned> next(stride);
      for(unsigned r=low;r<=high;++r) {unsigned &head=first[row[r].kernel];next[r]=head;head=r;}
      for(unsigned r=low;r+2<=high;++r) {
        auto hit=[&](unsigned j,unsigned t){
          const Word key=(Word(r)<<32)|(Word(std::min(j,t))<<16)|std::max(j,t);
          auto &record=totals[key];if(record.count<record.first.size()) record.first[record.count]=start+i;
          ++record.count;++hits;
        };
        const Word k=row[r].kernel, p=row[r].prime;
        if(k==1) {
          for(unsigned j=r+1;j<high;++j)
            for(unsigned t=first.find(row[j].kernel)->second;t>j;t=next[t]) hit(j,t);
        } else {
          auto check=[&](Word j){
            const Word h=row[j].kernel;if(h%p) return;
            const Word g=std::gcd(k,h);const Wide wanted=Wide(k/g)*(h/g);
            if(wanted>largest)return;
            auto it=first.find(Word(wanted)); if(it==first.end())return;
            for(unsigned t=it->second;t>r;t=next[t]) if(t!=j) hit(j,t);
          };
          for(Word j=r+p;j<=high;j+=p) check(j);
          if((2ULL*r)%p) for(Word j=r+p-(2ULL*r)%p;j<=high;j+=p) check(j);
        }
      }
    }
  }
  const Word width=high-low+1,triple=width*(width-1)*(width-2)/6;
  std::map<unsigned,Word> histogram;histogram[1]=triple-totals.size();
  std::vector<Word> export_keys;
  for(auto &[key,record]:totals) {++histogram[record.count+1]; export_keys.push_back(key);}
  std::sort(export_keys.begin(),export_keys.end());
  std::cout<<"bounds "<<low<<' '<<high<<' '<<limit<<"\ntriples "<<triple<<"\nadditional_incidences "<<hits<<'\n';
  for(auto [count,n]:histogram)std::cout<<"histogram "<<count<<' '<<n<<'\n';
  for(Word key:export_keys){const auto &z=totals[key];std::cout<<"model "<<(key>>32)<<' '<<((key>>16)&65535)<<' '<<(key&65535)<<' '<<z.count+1<<" 1";for(unsigned j=0;j<z.count&&j<z.first.size();++j)std::cout<<' '<<z.first[j];std::cout<<'\n';}
}
