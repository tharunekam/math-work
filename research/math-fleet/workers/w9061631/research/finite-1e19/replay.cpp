// Independent finite replay. Build with g++ -O3 -std=c++20 replay.cpp -lcrypto -o replay.
#include <algorithm>
#include <bit>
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
struct Family{U a,d,f,m;};
std::string digest(const std::vector<U>& sorted){
  EVP_MD_CTX* ctx=EVP_MD_CTX_new();check(ctx&&EVP_DigestInit_ex(ctx,EVP_sha256(),nullptr),"sha init");
  for(U k:sorted){const auto line=std::to_string(k)+"\n";check(EVP_DigestUpdate(ctx,line.data(),line.size()),"sha update");}
  unsigned char bytes[64];unsigned len=0;check(EVP_DigestFinal_ex(ctx,bytes,&len)&&len==32,"sha final");EVP_MD_CTX_free(ctx);
  std::ostringstream out;out<<std::hex<<std::setfill('0');for(unsigned i=0;i<len;i++)out<<std::setw(2)<<unsigned(bytes[i]);return out.str();
}
void verify(U n,const Family& t){
  cpp_int p=n,a=t.a,d=t.d,f=t.f,m=5*a*d,N=a*m+1;
  check(a>0&&d>0&&f>0&&N%f==0&&(p+f)%m==0,"family factors at "+std::to_string(n));
  cpp_int e=N/f,v=(p+f)/m,h=v*e-a,X=a*d*v,Y=h*d*v,Z=a*h*d*p;
  check(0<X&&X<Y&&Y<Z&&5*X*Y*Z==p*(X*Y+X*Z+Y*Z)&&p<5*X&&5*X<=3*p&&
    X%a==0&&X%v==0&&5*X-p==f&&v+p*a==f*h,"ordered divisors at "+std::to_string(n));
}
int main(int argc,char**argv){
  check(argc==4,"usage: replay registered-R2.lean families-1e19.json expected-index-digests.txt");
  const std::string parent=read(argv[1]),bank=read(argv[2]);const auto where=parent.rfind("def H2 : Prop :=");
  check(where!=std::string::npos,"missing H2");const auto begin=parent.find("([(11,1594)",where),end=parent.find("] : List (ℕ × ℕ))",begin);
  check(begin!=std::string::npos&&end!=std::string::npos,"missing mask list");std::string masks=parent.substr(begin,end-begin);
  std::vector<Mask> tests;std::regex pair(R"(\(([0-9]+),([0-9]+)\))"),triple(R"(\[\s*([0-9]+)\s*,\s*([0-9]+)\s*,\s*([0-9]+)\s*\])");
  for(std::sregex_iterator it(masks.begin(),masks.end(),pair),last;it!=last;++it){
    int q=std::stoi((*it)[1]);cpp_int bits((*it)[2].str());Mask rule{q,{},{},0};
    for(int r=0;r<q;r++)rule.pass.push_back(static_cast<int>((bits>>r)&1));tests.push_back(rule);
  }
  check(tests.size()==25,"expected 25 registered masks");std::vector<Family> families;
  for(std::sregex_iterator it(bank.begin(),bank.end(),triple),last;it!=last;++it){
    U a=std::stoull((*it)[1]),d=std::stoull((*it)[2]),f=std::stoull((*it)[3]);
    check(a&&d&&f&&(5*a*a*d+1)%f==0,"bad family");families.push_back({a,d,f,5*a*d});
  }
  check(families.size()>=1684,"incomplete family bank");std::vector<U> rows{1};U period=base;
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
  U seen=0,unit=0;std::vector<U> matches(families.size(),0);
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
      for(std::size_t i=0;i<families.size();i++){const auto& f=families[i];
        if((p%f.m+f.f)%f.m==0){verify(p,f);matches[i]++;found=true;break;}}
      check(found,"no positive witnesses for "+std::to_string(p));
    }
  }
  std::ifstream expected(argv[3]);check(bool(expected),"missing digests");U checked=0;
  for(unsigned s=0;s<shards.size();s++){
    auto& ks=shards[s];std::sort(ks.begin(),ks.end());check(std::adjacent_find(ks.begin(),ks.end())==ks.end(),"duplicate index");
    std::string wanted;check(bool(expected>>wanted),"missing shard digest");const std::string actual=digest(ks);check(actual==wanted,"shard digest "+std::to_string(s));
    checked+=ks.size();std::cout<<"SHARD "<<s<<" "<<ks.size()<<" "<<actual<<"\n";
  }
  std::string extra;check(!(expected>>extra)&&checked==seen&&unit==1,"all-shard accounting");
  std::cout<<"VERIFIED rows="<<rows.size()<<" masks=25 families="<<families.size()<<" survivors="<<seen<<" unit="<<unit<<" ordered="<<seen-unit<<" upper="<<upper<<"\n";
}
