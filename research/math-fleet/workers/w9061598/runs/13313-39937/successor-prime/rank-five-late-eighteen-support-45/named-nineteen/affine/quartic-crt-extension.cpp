#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <utility>
#include <vector>

using U=std::uint64_t;
using Wide=unsigned __int128;
static_assert(sizeof(unsigned long)==8, "GMP conversion requires an LP64 host");
constexpr std::array<U,30> P{7,29,41,53,61,73,89,5,17,37,97,101,109,113,11,19,23,31,43,47,59,67,71,79,83,103,107,127,131,137};
using Tabs=std::array<std::vector<unsigned char>,30>;
U modpower(U a,U e,U p){U x=1;while(e){if(e&1)x=x*a%p;a=a*a%p;e>>=1;}return x;}
Tabs masks(const mpz_class& C,unsigned h){
 Tabs out;
 for(unsigned i=0;i<P.size();i++){
  const U p=P[i],degree=(p%4==1?4:2),ex=(p-1)/degree;
  const U wanted=modpower(mpz_fdiv_ui(C.get_mpz_t(),p),ex,p);
  out[i].resize(p);
  for(U k=0;k<p;k++){
   const U r=(13313+39936*k)%p;
   out[i][k]=(r!=0&&modpower(r,h*ex,p)==wanted);
  }
  if(std::count(out[i].begin(),out[i].end(),1)!=ex)throw std::runtime_error("wrong class count");
 }
 return out;
}
struct Wheel{
 U m=1;std::vector<U> entries{0};
 Wheel(const Tabs& tab,unsigned begin,unsigned end){
  for(unsigned i=begin;i<end;i++){
   const U p=P[i];std::vector<std::vector<unsigned>> lifts(p);
   for(U rem=0;rem<p;rem++)for(unsigned t=0;t<p;t++)if(tab[i][(rem+(m%p)*t)%p])lifts[rem].push_back(t);
   std::vector<U> next;next.reserve(entries.size()*lifts[0].size());
   for(const U b:entries)for(unsigned t:lifts[b%p])next.push_back(b+m*t);
   entries.swap(next);m*=p;
  }
 }
};
struct Filter{
 U m=1;std::vector<unsigned char> tab;
 Filter(const Tabs& ts,unsigned lo,unsigned hi){
  for(unsigned i=lo;i<hi;i++)m*=P[i];tab.assign(m,1);
  for(unsigned i=lo;i<hi;i++)for(U k=0;k<m;k++)if(!ts[i][k%P[i]])tab[k]=0;
 }
};
U inv(U a,U m){
 mpz_class za(static_cast<unsigned long>(a)),zm(static_cast<unsigned long>(m)),out;
 if(!mpz_invert(out.get_mpz_t(),za.get_mpz_t(),zm.get_mpz_t()))throw std::runtime_error("CRT inverse");
 return out.get_ui();
}
struct Report{U merged=0;std::vector<U> after,survivors;};
Report walk(const Tabs& tab,U low,U high,bool narrow=false){
 Wheel A(tab,0,narrow?3:7),B(tab,narrow?3:7,narrow?6:14);
 const U mi=inv(A.m,B.m);
 for(auto& b:B.entries)b=Wide(b)*mi%B.m;
 std::sort(B.entries.begin(),B.entries.end());
 std::vector<Filter> extra;for(unsigned i=narrow?6:14;i<P.size();i+=3)extra.emplace_back(tab,i,std::min(unsigned(P.size()),i+3));
 Report out;out.after.resize(extra.size());
 for(const U a:A.entries){
  if(a>high)continue;
  const U lo=a>=low?0:(low-a+A.m-1)/A.m,hi=(high-a)/A.m;
  if(lo>hi)continue;
  const U delta=Wide(a)*mi%B.m,L=lo+delta,R=hi+delta;
  for(U shift=L/B.m*B.m;shift<=R;shift+=B.m){
   const U left=L>shift?L-shift:0,right=std::min(B.m,R-shift+1);
   auto first=std::lower_bound(B.entries.begin(),B.entries.end(),left),last=std::lower_bound(first,B.entries.end(),right);
   out.merged+=last-first;
   for(;first!=last;first++){
    const U t=*first+shift-delta,k=a+A.m*t;
    if(k<low||k>high)throw std::runtime_error("outside interval");
    unsigned g=0;while(g<extra.size()&&extra[g].tab[k%extra[g].m])out.after[g++]++;
    if(g==extra.size())out.survivors.push_back(k);
   }
  }
 }
 return out;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;const unsigned h=std::stoul(argv[1]);const U low=std::stoull(argv[2]),high=std::stoull(argv[3]);
 if((h!=1&&h!=3)||high<low||high>84770460386522944ULL)return 2;
 const mpz_class C=((mpz_class(1)<<3328)+1)/(((mpz_class(1)<<256)+1)*13313*39937);
 U planted=236789;
 for(;;planted++){bool ok=true;for(auto p:P)if(!( (39936*planted+13313)%p)){ok=false;break;}if(ok)break;}
 mpz_class trial;mpz_ui_pow_ui(trial.get_mpz_t(),39936*planted+13313,h);
 const auto check=masks(trial,h);
 auto cal=walk(check,planted-2000,planted+2000,true);
 std::vector<U> naive;for(U k=planted-2000;k<=planted+2000;k++){bool ok=true;for(unsigned i=0;i<P.size();i++)if(!check[i][k%P[i]]){ok=false;break;}if(ok)naive.push_back(k);}
 std::sort(cal.survivors.begin(),cal.survivors.end());
 if(cal.survivors!=naive||!std::binary_search(naive.begin(),naive.end(),planted))return 3;
 const auto out=walk(masks(C,h),low,high);
 std::cout<<"a_mod4 "<<h<<" closed "<<low<<" "<<high<<" control "<<planted<<" merged "<<out.merged<<"\n";
 for(U v:out.after)std::cout<<v<<" ";std::cout<<"\n";
 unsigned hits=0;
 for(U k:out.survivors){
  const mpz_class r=mpz_class(static_cast<unsigned long>(k))*39936+13313,rem=C%r;
  std::cout<<k<<" "<<r<<" "<<rem<<"\n";if(rem==0)hits++;
 }
 std::cout<<"survivors "<<out.survivors.size()<<" hits "<<hits<<"\n";
 return hits?4:0;
}
