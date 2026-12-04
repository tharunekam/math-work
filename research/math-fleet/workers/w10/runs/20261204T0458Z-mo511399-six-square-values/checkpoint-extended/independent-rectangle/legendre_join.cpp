#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=uint32_t;using W=uint64_t;
std::vector<W> read(const char* file){std::ifstream f(file);std::vector<W> out;W n;while(f>>n)out.push_back(n);if(out.empty()||!std::is_sorted(out.begin(),out.end())||std::adjacent_find(out.begin(),out.end())!=out.end()||out[0]==0)throw std::runtime_error("invalid integer pool");return out;}
struct Prime{U p;std::vector<uint8_t> nonresidue;std::vector<U> coeff;};
int main(int argc,char**argv){
 if(argc!=5)return 2;auto A=read(argv[1]),X=read(argv[2]);U need=std::stoul(argv[3]),cap=std::stoul(argv[4]),N=A.size();if(N>10000||X.size()>15000 || need<2)return 3;
 std::vector<Prime> primes;for(U p=50021;primes.size()<128;p+=2){bool prime=true;for(U j=3;j*j<=p;j+=2)if(p%j==0){prime=false;break;}if(!prime)continue;Prime s{p,std::vector<uint8_t>(p,1),{}};for(U j=0;j<p;j++)s.nonresidue[W(j)*j%p]=0;for(W a:A)s.coeff.push_back(a%p);primes.push_back(std::move(s));}
 std::unordered_map<W,int> first;std::vector<std::vector<U>> repeated;std::vector<W> repeatkey;W pairs=0,parity=0,hits=0;U processed=0,insufficient=0;
 auto start=std::chrono::steady_clock::now();constexpr U MASK=(1U<<17)-1;std::vector<int> slots(MASK+1),next(N);std::vector<W> labels(N);std::vector<mpz_class> values(N);mpz_class prod,tmp;
 for(U row=0;row<X.size();row++){
  std::fill(labels.begin(),labels.end(),0);U used=0;for(const auto&s:primes){
   U xp=X[row]%s.p;bool ok=true;for(U a:s.coeff)if((W(a)*xp+1)%s.p==0){ok=false;break;}if(!ok)continue;
   for(U i=0;i<N;i++)labels[i]|=W(s.nonresidue[(W(s.coeff[i])*xp+1)%s.p])<<used;
   if(++used==64)break;
  }
  if(used==0)throw std::runtime_error("no sound common prime");if(used<64)++insufficient;
  std::fill(slots.begin(),slots.end(),-1);
  for(U i=0;i<N;i++){U s=labels[i]&MASK;next[i]=slots[s];slots[s]=i;values[i]=mpz_class(A[i])*X[row]+1;}
  for(U a=0;a+2<N;a++)for(U b=a+1;b+1<N;b++){
   W wanted=labels[a]^labels[b];++pairs;
   for(int c=slots[wanted&MASK];c>int(b);c=next[c])if(labels[c]==wanted){
    parity++;mpz_mul(tmp.get_mpz_t(),values[a].get_mpz_t(),values[b].get_mpz_t());mpz_mul(prod.get_mpz_t(),tmp.get_mpz_t(),values[c].get_mpz_t());if(!mpz_perfect_square_p(prod.get_mpz_t()))continue;
    hits++;W key=(W(a)*N+b)*N+c;auto [it,novel]=first.try_emplace(key,row);
    if(!novel){if(it->second>=0){repeatkey.push_back(key);repeated.push_back({U(it->second),row});it->second=-int(repeated.size());}else repeated[-it->second-1].push_back(row);}
   }
  }
  processed++;if(first.size()>cap)break;
 }
 U out=0,best=0;for(U i=0;i<repeated.size();i++){
  const auto&xs=repeated[i];if(xs.size()<need)continue;W key=repeatkey[i];U c=key%N;key/=N;U b=key%N,a=key/N;std::cout<<A[a]<<'\t'<<A[b]<<'\t'<<A[c]<<'\t'<<xs.size();for(U s:xs)std::cout<<'\t'<<X[s];std::cout<<'\n';out++;best=std::max<U>(best,xs.size());
 }
 std::cerr<<"coefficients="<<A.size()<<" inputs="<<X.size()<<" processed="<<processed<<" less_than_64_filters="<<insufficient<<" pairs="<<pairs<<" parity_pass="<<parity<<" exact_hits="<<hits<<" distinct="<<first.size()<<" candidates="<<out<<" max="<<best<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<'\n';return processed==X.size()?0:4;
}
