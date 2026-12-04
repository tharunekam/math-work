#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using U=uint32_t;using W=uint64_t;
using Clock=std::chrono::steady_clock;
struct Prime{U p;std::vector<uint8_t> nonsquare;};
static U inverse(U a,U p){int64_t b=p,u=1,v=0,x=a;while(b){int64_t k=x/b,r=x%b,t=u-k*v;x=b;b=r;u=v;v=t;}return (u%p+p)%p;}
static W key(U a,U b,U c,U N){return (W(a)*(N+1)+b)*(N+1)+c;}
static std::vector<U> numbers(const char* file){std::ifstream in(file);if(!in)throw std::runtime_error("missing integer input");std::vector<U> xs;U x;while(in>>x)xs.push_back(x);if(!in.eof()||xs.empty()||xs[0]==0||!std::is_sorted(xs.begin(),xs.end())||std::adjacent_find(xs.begin(),xs.end())!=xs.end())throw std::runtime_error("invalid integer list");return xs;}
int main(int argc,char**argv){
 if(argc!=10)return 2;
 const U N=std::stoul(argv[1]),lo=std::stoul(argv[2]),hi=std::stoul(argv[3]);auto xs=numbers(argv[4]);const U threshold=std::stoul(argv[6]),seconds=std::stoul(argv[7]),keycap=std::stoul(argv[8]);const W probe_cap=std::stoull(argv[9]);
 if(N<3||N>8192||lo<1||hi>=N-1||lo>hi||!seconds||seconds>750||!keycap||keycap>5000000||threshold<2||xs.back()>16384||!probe_cap||probe_cap>108000000000ULL)return 3;
 std::unordered_map<W,std::set<W>> known;std::ifstream seeds(argv[5]);if(!seeds)return 4;std::string line;
 while(std::getline(seeds,line)){std::istringstream source(line);U a,b,c,k;if(!(source>>a>>b>>c>>k)||a==0||a>=b||b>=c||c>N||k<3||std::gcd(std::gcd(a,b),c)!=1)throw std::runtime_error("invalid seed coefficients");W index=key(a,b,c,N),v;for(U i=0;i<k;i++){if(!(source>>v)||!v||!known[index].insert(v).second)throw std::runtime_error("invalid seed input");}if(source>>v)throw std::runtime_error("extra seed input");}
 std::vector<Prime> primes;for(U p=50021;primes.size()<128;p+=2){bool prime=true;for(U j=3;j*j<=p;j+=2)if(p%j==0){prime=false;break;}if(!prime)continue;Prime s{p,std::vector<uint8_t>(p,1)};for(U i=0;i<p;i++)s.nonsquare[W(i)*i%p]=0;primes.push_back(std::move(s));}
 constexpr U mask=(1U<<18)-1;std::vector<int> slots(mask+1),next(N+1);std::vector<W> sig(N+1);std::vector<U> factors(N+1);
 std::unordered_map<W,int> first;std::vector<std::vector<U>> repeats;std::vector<W> repeat_keys;std::unordered_map<W,std::set<W>> gains;
 U processed=0;W probes=0,passes=0,positives=0;mpz_class value;auto start=Clock::now();std::string status="bounded_complete";
 W per_row=0;for(U a=lo;a<=hi;a++)per_row+=N-a-1;
 for(U x:xs){
  if(probes+per_row>probe_cap){status="partial_probe_cap";break;}
  if(first.size()>keycap){status="partial_distinct_key_cap";break;}
  if(std::chrono::duration<double>(Clock::now()-start).count()>seconds){status="partial_time_cap";break;}
  std::fill(sig.begin(),sig.end(),0);U bit=0;
  for(const auto&p:primes){U step=x%p.p;if(step && p.p-inverse(step,p.p)<=N)continue;U z=1;for(U a=1;a<=N;a++){z+=step;if(z>=p.p)z-=p.p;sig[a]|=W(p.nonsquare[z])<<bit;}if(++bit==64)break;}
  if(bit!=64)throw std::runtime_error("insufficient zero-free primes");
  std::fill(slots.begin(),slots.end(),-1);for(U i=1;i<=N;i++){U s=sig[i]&mask;next[i]=slots[s];slots[s]=i;factors[i]=i*x+1;}
  for(U a=lo;a<=hi;a++)for(U b=a+1;b<N;b++){
   W want=sig[a]^sig[b];++probes;
   for(int c=slots[want&mask];c>int(b);c=next[c])if(sig[c]==want){
    passes++;if(std::gcd(std::gcd(a,b),U(c))!=1)continue;
    mpz_set_ui(value.get_mpz_t(),factors[a]);mpz_mul_ui(value.get_mpz_t(),value.get_mpz_t(),factors[b]);mpz_mul_ui(value.get_mpz_t(),value.get_mpz_t(),factors[c]);if(!mpz_perfect_square_p(value.get_mpz_t()))continue;
    ++positives;W k=key(a,b,c,N);auto seed=known.find(k);if(seed!=known.end()){if(!seed->second.count(x))gains[k].insert(x);continue;}
    auto [it,novel]=first.try_emplace(k,x);if(novel)continue;
    if(it->second>0){repeat_keys.push_back(k);repeats.push_back({U(it->second),x});it->second=-int(repeats.size());}else repeats[-it->second-1].push_back(x);
   }
  }
  processed++;
 }
 auto emit=[&](W k,const auto& values){U c=k%(N+1);k/=(N+1);U b=k%(N+1),a=k/(N+1);std::cout<<a<<'\t'<<b<<'\t'<<c<<'\t'<<values.size();for(auto x:values)std::cout<<'\t'<<x;std::cout<<'\n';};
 for(U i=0;i<repeats.size();i++)if(repeats[i].size()>=threshold)emit(repeat_keys[i],repeats[i]);for(auto&item:gains){auto complete=known[item.first];complete.insert(item.second.begin(),item.second.end());emit(item.first,complete);}
 std::cerr<<"status="<<status<<" input_count="<<xs.size()<<" processed="<<processed<<" last_x="<<(processed?xs[processed-1]:0)<<" probes="<<probes<<" parity_survivors="<<passes<<" exact_primitive_hits="<<positives<<" distinct_unseeded="<<first.size()<<" seeded_gains="<<gains.size()<<" seconds="<<std::chrono::duration<double>(Clock::now()-start).count()<<'\n';return 0;
}
