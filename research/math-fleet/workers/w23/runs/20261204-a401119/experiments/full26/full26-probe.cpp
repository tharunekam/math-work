// OEIS A401119, dimension 26: bounded rejection-witness search only.
// Build: g++ -std=c++17 -O3 -DNDEBUG -Wall -Wextra -pedantic full26-probe.cpp -o full26-probe
// Example: ./full26-probe full26-candidates.txt benchmark 96 0 131072 90
// Shard mode: ./full26-probe full26-candidates.txt shard <shard_count> <zero_based_shard_id> <sample_limit> <wall_seconds>
// stdout: TSV metadata + one result per candidate. A partial sample never certifies DU4.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using U=std::uint32_t;
using Clock=std::chrono::steady_clock;
constexpr U n=26,N=U(1)<<n,M=N-1;
constexpr U left(U x,U k){return k==0?x:((x<<k)&M)|(x>>(n-k));}
struct RefField{
 U poly;
 explicit RefField(U p):poly(p){}
 U mul(U a,U b)const{U r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&N)a^=poly;}return r;}
 U pow(U x,U d)const{U r=1;while(d){if(d&1)r=mul(r,x);d>>=1;x=mul(x,x);}return r;}
 static int degree(U a){return a?31-__builtin_clz(a):-1;}
 static U mod(U a,U b){while(a&&degree(a)>=degree(b))a^=b<<(degree(a)-degree(b));return a;}
 static U gcd(U a,U b){while(b){U t=mod(a,b);a=b;b=t;}return a;}
 bool primitive()const{
  if(degree(poly)!=26||!(poly&1))return false;
  // Rabin irreducibility: prime factors of n=26 are 2 and 13.
  if(pow(2,N)!=2||gcd(pow(2,U(1)<<13)^2,poly)!=1||gcd(pow(2,4)^2,poly)!=1)return false;
  if(pow(2,M)!=1)return false;
  for(U p:{3u,2731u,8191u})if(pow(2,M/p)==1)return false;
  return true;
 }
 bool verify(U d,U b,U x,U y,U z)const{
  std::array<U,6> v={x,x^1u,y,y^1u,z,z^1u};std::sort(v.begin(),v.end());
  if(v.back()>=N||std::adjacent_find(v.begin(),v.end())!=v.end())return false;
  for(U p:{x,y,z})if((pow(p,d)^pow(p^1u,d))!=b)return false;
  return true;
 }
};
U find_poly(){for(U p=N+1;p<2*N;p+=2)if(RefField(p).primitive())return p;throw std::runtime_error("no primitive polynomial");}
struct Field{
 std::vector<U> exp,log;
 std::array<U,8192> sqlo{},sqhi{};std::array<U,8192> sq13lo{},sq13hi{};
 explicit Field(const RefField& f):exp(M),log(N){
  U x=1;for(U e=0;e<M;e++){exp[e]=x;log[x]=e;x<<=1;if(x&N)x^=f.poly;}
  if(x!=1)throw std::runtime_error("bad generator cycle");
  for(U i=0;i<8192;i++){sqlo[i]=f.mul(i,i);sqhi[i]=f.mul(i<<13,i<<13);sq13lo[i]=f.pow(i,U(1)<<13);sq13hi[i]=f.pow(i<<13,U(1)<<13);}
 }
 U square(U x)const{return sqlo[x&8191]^sqhi[x>>13];}
 U conjugate(U x)const{return sq13lo[x&8191]^sq13hi[x>>13];}
 U power(U exponent,U d)const{return exp[(std::uint64_t(exponent)*d)%M];}
 U to_pair(U x)const{return (x^1u)<x?x^1u:x;}
 // Given the two input logarithms, calculate the original derivative.
 U derivative(U lx,U ly,U d)const{return power(lx,d)^power(ly,d);}
};
struct Input{U x,lx,ly;};
std::vector<Input> make_inputs(const Field& f,U limit){
 std::vector<Input> v;v.reserve(limit);
 // No need to deduplicate input-orbits here: outputs store different aligned
 // x-pairs only. Repeated Frobenius-related inputs therefore cannot create a false witness.
 for(U ordinal=0;v.size()<limit;ordinal++){
  U j=U(std::uint64_t(ordinal)*0x009e3779u)&((U(1)<<25)-1),x=j<<1;
  if(x<2||f.conjugate(x)==x||f.conjugate(x)==(x^1u))continue;
  v.push_back({x,f.log[x],f.log[x^1u]});
 }
 return v;
}
struct Work {U index,d;};
struct Outcome{U checked=0,b=0,x=0,y=0,z=0;bool reject=false;};
struct Slot{U key=0,x=0,y=0;};
struct Scanner{
 const Field& f;const RefField& ref;const std::vector<Input>& samples;std::vector<Slot> table;U mask;
 Scanner(const Field& ff,const RefField& rr,const std::vector<Input>& s):f(ff),ref(rr),samples(s){U cap=1;while(cap<2*s.size()+2)cap<<=1;table.resize(cap);mask=cap-1;}
 U aligned(const Input& t,U k)const{return (k?f.power(t.lx,U(1)<<k):t.x)&~1u;}
 bool add(U b,U x,Outcome& o){
  const U key=b+1;U h=(b*0x9e3779b1u)&mask;
  while(table[h].key!=0&&table[h].key!=key)h=(h+1)&mask;
  Slot& s=table[h];
  if(s.key==0){s.key=key;s.x=x;s.y=N;return false;}
  if(s.x==x||s.y==x)return false;
  if(s.y==N){s.y=x;return false;}
  o.reject=true;o.b=b;o.x=s.x;o.y=s.y;o.z=x;return true;
 }
 Outcome scan(U d){
  std::fill(table.begin(),table.end(),Slot{});Outcome o;
  for(const auto& t:samples){
   ++o.checked;U b=f.derivative(t.lx,t.ly,d);
   // Nonzero derivative follows from permutation status. Represent output
   // Frobenius classes by minimal binary rotation of their multiplicative log.
   if(!b)throw std::runtime_error("unexpected zero derivative of permutation");
   U bl=f.log[b],best=bl,kbest=0,cur=bl;
   for(U k=1;k<n;k++){cur=left(cur,1);if(cur<best){best=cur;kbest=k;}}
   U bout=f.exp[best];U aligned0=aligned(t,kbest);
   if(add(bout,aligned0,o))break;
   // If b is in a proper subfield, several Frobenius powers attain the same
   // canonical output. Insert every corresponding pair with distinctness checks.
   if(left(bl,2)==bl||left(bl,13)==bl){
    cur=bl;for(U k=0;k<n;k++,cur=left(cur,1))if(k!=kbest&&cur==best)
     if(add(bout,aligned(t,k),o))break;
    if(o.reject)break;
   }
  }
  if(o.reject&&!ref.verify(d,o.b,o.x,o.y,o.z))throw std::runtime_error("independent full-power witness verification failed");
  return o;
 }
};
U parse(const std::string& s){std::size_t j=0;unsigned long long v=std::stoull(s,&j);if(j!=s.size()||v>std::numeric_limits<U>::max())throw std::runtime_error("bad integer");return U(v);}
int main(int argc,char**argv)try{
 if(argc!=7)throw std::runtime_error("usage: candidates.txt benchmark|shard count id sample_limit wall_seconds");
 std::string mode=argv[2];U count=parse(argv[3]),id=parse(argv[4]),limit=parse(argv[5]),wall=parse(argv[6]);
 if(!count||limit<1||limit>(1u<<20)||wall<1||wall>3600)throw std::runtime_error("bounded arguments out of range");
 std::ifstream in(argv[1]);if(!in)throw std::runtime_error("cannot open candidates");std::vector<U> ds;U d;
 while(in>>d){if(d<1||d>=M||std::gcd(d,M)!=1||(!ds.empty()&&d<=ds.back()))throw std::runtime_error("invalid candidate list");ds.push_back(d);}
 if(!in.eof()||ds.size()!=39359)throw std::runtime_error("expected exactly 39359 sorted candidates");
 std::vector<Work> work;
 if(mode=="benchmark"){if(id!=0||count>ds.size())throw std::runtime_error("bad benchmark arguments");for(U j=0;j<count;j++){U k=U((std::uint64_t(2*j+1)*ds.size())/(2ull*count));work.push_back({k,ds[k]});}}
 else if(mode=="shard"){if(id>=count||count>ds.size())throw std::runtime_error("bad shard arguments");for(U k=id;k<ds.size();k+=count)work.push_back({k,ds[k]});}
 else throw std::runtime_error("unknown mode");
 auto begin=Clock::now();auto secs=[&](){return std::chrono::duration<double>(Clock::now()-begin).count();};
 U poly=find_poly();RefField rf(poly);Field field(rf);auto sample=make_inputs(field,limit);
 Scanner scan(field,rf,sample);
 std::cout<<"# schema\tA401119-full26-probe-v1\n# field\tGF(2)[X]/primitive_poly\n# poly_decimal\t"<<poly
 <<"\n# generator\t2\n# pos_weight\t"<<__builtin_popcount(poly)
 <<"\n# candidates\t"<<ds.size()<<"\n# mode\t"<<mode<<"\n# count\t"<<count<<"\n# id\t"<<id<<"\n# sample_limit\t"<<limit
 <<"\n# wall_budget_seconds\t"<<wall<<"\n# setup_seconds\t"<<secs()<<"\n# independent_verify\tcarryless-polynomial-full-exponent-every-witness\n"
 <<"index\texponent\tstatus\tpairs_checked\toutput\tpair_x\tpair_y\tpair_z\n";
 U rejected=0,partial=0,done=0;std::uint64_t pairs=0;
 for(auto w:work){
  if(secs()>=wall)break;
  Outcome o=scan.scan(w.d);done++;pairs+=o.checked;rejected+=o.reject;partial+=!o.reject;
  std::cout<<w.index<<'\t'<<w.d<<'\t'<<(o.reject?"REJECT_VERIFIED":"UNRESOLVED_AFTER_SAMPLE")<<'\t'<<o.checked<<'\t'<<o.b<<'\t'<<o.x<<'\t'<<o.y<<'\t'<<o.z<<'\n';
 }
 std::cout<<"# scheduled\t"<<work.size()<<"\n# processed\t"<<done<<"\n# unprocessed\t"<<work.size()-done<<"\n# rejected\t"<<rejected
 <<"\n# unresolved_after_sample\t"<<partial<<"\n# pairs_evaluated\t"<<pairs<<"\n# elapsed_seconds\t"<<secs()<<"\n";
 return done==work.size()?0:3;
}catch(const std::exception&ex){std::cerr<<"error: "<<ex.what()<<'\n';return 2;}
