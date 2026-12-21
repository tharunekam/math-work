// Independent C++20 verification of all explicit first-divisor certificates through 10^19.
#include <algorithm>
#include <bit>
#include <numeric>
#include <unordered_map>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <regex>
#include <vector>
#include <string>
#include <stdexcept>
#include <openssl/evp.h>
#include <boost/multiprecision/cpp_int.hpp>
using U=std::uint64_t;
using boost::multiprecision::cpp_int;
constexpr U base=278460, step=100000000000000000ULL, upper=10000000000000000000ULL;
void check(bool test,const std::string& message){if(!test)throw std::runtime_error(message);}
std::string read(const char* path){std::ifstream f(path);check(bool(f),"input unavailable");std::ostringstream out;out<<f.rdbuf();return out.str();}
struct Mask{int q;std::vector<int> pass;std::vector<U> words;int advance;};

std::string digest(const std::vector<U>& sorted){
  EVP_MD_CTX* ctx=EVP_MD_CTX_new();check(ctx&&EVP_DigestInit_ex(ctx,EVP_sha256(),nullptr),"sha init");
  for(U k:sorted){const auto line=std::to_string(k)+"\n";check(EVP_DigestUpdate(ctx,line.data(),line.size()),"sha update");}
  unsigned char bytes[64];unsigned len=0;check(EVP_DigestFinal_ex(ctx,bytes,&len)&&len==32,"sha final");EVP_MD_CTX_free(ctx);
  std::ostringstream out;out<<std::hex<<std::setfill('0');for(unsigned i=0;i<len;i++)out<<std::setw(2)<<unsigned(bytes[i]);return out.str();
}
using Wide=unsigned __int128;
struct Slope {unsigned r,s,t;};
struct PrimeRow {
  unsigned q,allowed;
  std::vector<unsigned> owner;
  std::vector<Slope> slopes;
  unsigned marked=0;
};
std::vector<unsigned> divisors(unsigned h) {
  std::vector<unsigned> values;
  for(unsigned d=1;d*d<=h;d++)if(h%d==0){values.push_back(d);if(d*d!=h)values.push_back(h/d);}
  std::sort(values.begin(),values.end());
  return values;
}
U power(U a,unsigned b,unsigned q){
  U x=1;
  while(b){if(b&1)x=x*a%q;a=a*a%q;b>>=1;}
  return x;
}
std::vector<PrimeRow> rules(const std::vector<Mask>& masks) {
  constexpr unsigned limit=100000;std::vector<bool> composite(limit+1,false);
  for(unsigned i=2;i*i<=limit;i++)if(!composite[i])for(unsigned j=i*i;j<=limit;j+=i)composite[j]=true;
  std::vector<PrimeRow> rows;
  for(unsigned q=19;q<=limit;q+=5){
    if(composite[q]||base%q==0)continue;
    auto filter=std::find_if(masks.begin(),masks.end(),[q](const Mask& a){return a.q==int(q);});
    unsigned allowed=q;
    if(filter!=masks.end())allowed=std::count(filter->pass.begin(),filter->pass.end(),1);
    PrimeRow row{q,allowed,std::vector<unsigned>(q,0),{},0};
    for(unsigned r:divisors((q+1)/5)){
      U inv=power(r,q-2,q);
      for(unsigned s:divisors((q+1)/(5*r))){
        if(std::gcd(r,s)!=1)continue;
        unsigned residue=(q-s*inv%q)%q;
        if((filter!=masks.end()&&!filter->pass[residue])||row.owner[residue])continue;
        row.slopes.push_back({r,s,(q+1)/(5*r*s)});
        row.owner[residue]=row.slopes.size();row.marked++;
      }
    }
    if(row.marked)rows.push_back(std::move(row));
  }
  std::sort(rows.begin(),rows.end(),[](const auto& a,const auto& b){
    auto left=U(a.marked)*b.allowed,right=U(b.marked)*a.allowed;
    return left==right?a.q<b.q:left>right;
  });
  return rows;
}
struct Certificate{unsigned q;Slope slope;};
struct Worst {U n=1,d=0,x=0;unsigned q=0,r=0,s=0,t=0;};
void verify(U n,unsigned q,const Slope& a,Worst& worst) {
  Wide r=a.r,s=a.s,t=a.t,nn=n;
  check(r&&s&&t&&q+1==5*r*s*t&&(r*nn+s)%q==0,"invalid slope at "+std::to_string(n));
  Wide k=(r*nn+s)/q,x=s*t*k;
  check(k&&nn<5*x&&3*x<=nn,"first denominator at "+std::to_string(n));
  Wide d=5*x-nn;
  check(x%s==0&&x%k==0&&(s+k)%d==0&&q*d==nn+5*s*s*t&&108*d<=nn,"weighted offset at "+std::to_string(n));
  if(d*worst.n>nn*worst.d)worst={n,U(d),U(x),q,a.r,a.s,a.t};
}
int main(int argc,char**argv){
  check(argc==4,"usage: replay registered-R2.lean positive-tail.tsv expected-index-digests.txt");
  const auto parent=read(argv[1]);const auto where=parent.rfind("def H2 : Prop :=");
  check(where!=std::string::npos,"missing H2");const auto begin=parent.find("([(11,1594)",where),end=parent.find("] : List (ℕ × ℕ))",begin);
  check(begin!=std::string::npos&&end!=std::string::npos,"missing mask list");
  const std::string masks=parent.substr(begin,end-begin);std::vector<Mask> tests;
  const std::regex pair(R"(\(([0-9]+),([0-9]+)\))");
  for(std::sregex_iterator it(masks.begin(),masks.end(),pair),last;it!=last;++it){
    int q=std::stoi((*it)[1]);cpp_int bits((*it)[2].str());Mask rule{q,{},{},0};
    for(int r=0;r<q;r++)rule.pass.push_back(static_cast<int>((bits>>r)&1));
    tests.push_back(std::move(rule));
  }
  check(tests.size()==25,"expected 25 registered masks");
  auto small=rules(tests);std::unordered_map<U,Certificate> tails;std::ifstream tab(argv[2]);
  U id;unsigned q,r0,s0,t0;
  while(tab>>id>>q>>r0>>s0>>t0)check(tails.emplace(id,Certificate{q,{r0,s0,t0}}).second,"duplicate tail");
  check(tab.eof()&&tails.size()==1044,"tail fixture");
  std::vector<U> rows{1};U period=base;
  const std::vector<int> heads{23,43,29,19,59};
  for(int q:heads){
    auto it=std::find_if(tests.begin(),tests.end(),[&](auto& z){return z.q==q;});check(it!=tests.end(),"missing head");
    std::vector<U> fresh;for(U r:rows)for(int t=0;t<q;t++){U n=r+period*t;if(it->pass[n%q])fresh.push_back(n);}
    rows.swap(fresh);period*=q;tests.erase(it);
  }
  check(period==8952879122460ULL&&rows.size()==77280&&tests.size()==20,"independent CRT wheel");
  std::sort(tests.begin(),tests.end(),[](auto& a,auto& b){return std::count(a.pass.begin(),a.pass.end(),1)*b.q<std::count(b.pass.begin(),b.pass.end(),1)*a.q;});
  for(auto& s:tests){
    s.words.assign(s.q,0);const int stepMod=period%s.q;s.advance=64*stepMod%s.q;
    for(int r=0;r<s.q;r++)for(int t=0;t<64;t++)if(s.pass[(r+t*stepMod)%s.q])s.words[r]|=U(1)<<t;
  }
  std::vector<std::vector<U>> shards(100);
  U seen=0,unit=0,early=0,tailCount=0;unsigned maxQ=0;Worst worst;
  for(U r:rows){
    const U periods=(upper-r)/period+1, numWords=(periods+63)/64;std::vector<U> bits(numWords,~U(0));
    if(periods%64)bits.back()=(U(1)<<(periods%64))-1;
    for(const auto& test:tests){
      int phase=r%test.q;
      for(U& word:bits){word&=test.words[phase];phase+=test.advance;if(phase>=test.q)phase-=test.q;}
    }
    for(U j=0;j<numWords;j++)for(U word=bits[j];word;word&=word-1){
      const U t=64*j+std::countr_zero(word),p=r+period*t,k=(p-1)/base;
      check(p<=upper&&p%base==1,"outside finite statement");shards[(p-1)/step].push_back(k);seen++;
      if(p==1){unit++;continue;}
      bool found=false;
      for(const auto& row:small){
        auto hit=row.owner[p%row.q];
        if(hit){verify(p,row.q,row.slopes[hit-1],worst);found=true;early++;break;}
      }
      if(!found){
        auto it=tails.find(k);check(it!=tails.end(),"uncovered "+std::to_string(p));
        verify(p,it->second.q,it->second.slope,worst);maxQ=std::max(maxQ,it->second.q);tailCount++;tails.erase(it);
      }
    }
  }
  std::ifstream expected(argv[3]);check(bool(expected),"missing digests");U checked=0;
  for(unsigned s=0;s<shards.size();s++){
    auto& ks=shards[s];std::sort(ks.begin(),ks.end());check(std::adjacent_find(ks.begin(),ks.end())==ks.end(),"duplicate index");
    std::string wanted;check(bool(expected>>wanted),"missing shard digest");const std::string actual=digest(ks);check(actual==wanted,"shard digest "+std::to_string(s));
    checked+=ks.size();std::cout<<"SHARD "<<s<<" "<<ks.size()<<" "<<actual<<"\n";
  }
  std::string extra;check(!(expected>>extra)&&checked==seen&&unit==1,"all-shard accounting");
  check(seen==13736975&&early==13735930&&tailCount==1044&&tails.empty()&&maxQ==2094929,"full accounting");
  check(worst.n==1638183883796461ULL&&worst.d==15029209943109ULL,"sharp selected offset");
  std::cout<<"VERIFIED upper="<<upper<<" positives="<<(seen-unit)<<" small="<<early
    <<" tail="<<tailCount<<" maxQ="<<maxQ<<" worst_n="<<worst.n<<" worst_offset="<<worst.d
    <<" worst_x="<<worst.x<<" slope="<<worst.q<<","<<worst.r<<","<<worst.s<<","<<worst.t<<"\n";
}
