#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>

using U64=std::uint64_t;
using U32=std::uint32_t;
constexpr U64 G0=59ULL*61*67,G1=71ULL*73*79,G2=83;
const mpz_class C=[](){mpz_class a=1,b=1;a<<=3328;b<<=256;return mpz_class((a+1)/((b+1)*13313*39937));}();
mpz_class integer(U64 x){mpz_class a;mpz_import(a.get_mpz_t(),1,1,sizeof(x),0,0,&x);return a;}
struct Sieve{
  std::array<std::vector<U32>,84> permitted;
  static std::pair<U32,std::vector<U32>> wheel(const std::vector<int>&ps,const std::array<std::vector<U32>,84>&masks){
    U64 step=1;std::vector<U32> rows{0};
    for(int p:ps){
      size_t expected=rows.size()*((p-1)/2);
      std::vector<std::vector<U32>> lifts(p);
      for(int u=0;u<p;u++)for(int k=0;k<p;k++)if(masks[p][(u+k*(step%p))%p])lifts[u].push_back(k);
      std::vector<U32> next;next.reserve(expected);
      if(step*p>UINT32_MAX)throw std::runtime_error("wheel does not fit uint32");
      for(U32 row:rows)for(U32 k:lifts[row%p])next.push_back(U32(row+step*k));
      if(next.size()!=expected)throw std::runtime_error("incorrect CRT lift cardinality");
      step*=p;rows=std::move(next);
    }
    return {U32(step),std::move(rows)};
  }
  U64 ma,mb,inv;
  std::vector<U32>A,B;
  std::vector<unsigned char> zero,one,two;
  Sieve(){
    const std::vector<int> pA{47,43,37,23,19,11},pB{53,41,31,29,17,7,5};
    for(int p:{5,7,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83}){
      std::vector<bool> square(p);for(int i=1;i<p;i++)square[i*i%p]=true;
      bool want=square[mpz_fdiv_ui(C.get_mpz_t(),p)];
      for(int k=0;k<p;k++){int r=(13313+39936*k)%p;permitted[p].push_back(r&&square[r]==want);}
    }
    auto a=wheel(pA,permitted),b=wheel(pB,permitted);ma=a.first;mb=b.first;A=std::move(a.second);B=std::move(b.second);
    mpz_class inverse,x=integer(ma),y=integer(mb);if(mpz_invert(inverse.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t())==0)throw std::runtime_error("CRT wheel inverse");inv=inverse.get_ui();
    for(auto &z:B)z=U32(U64(z)*inv%mb);
    std::sort(A.begin(),A.end());std::sort(B.begin(),B.end());
    if(A.size()!=4303530||B.size()!=5241600||ma!=359453039||mb!=1162348565)throw std::runtime_error("original wheel binding");
    for(U64 k=0;k<G0;k++)zero.push_back(permitted[59][k%59]&&permitted[61][k%61]&&permitted[67][k%67]);
    for(U64 k=0;k<G1;k++)one.push_back(permitted[71][k%71]&&permitted[73][k%73]&&permitted[79][k%79]);
    for(U64 k=0;k<G2;k++)two.push_back(permitted[83][k%83]);
  }
  std::array<U64,4> scan(U32 first,U32 last,U64 lo,U64 hi)const{
    if(!(first<last&&last<=A.size()&&lo>=ma&&lo<=hi&&hi<=2444101513000335ULL))throw std::runtime_error("invalid scope");
    std::array<U64,4> count{};mpz_class n,rem;
    for(U32 index=first;index<last;index++){
      const U64 a=A[index],lower=(lo-a+ma-1)/ma,upper=(hi-a)/ma;if(lower>upper)continue;
      const U64 delta=a*inv%mb,left=lower+delta,right=upper+delta;
      for(U64 phase=left/mb*mb;phase<=right;phase+=mb){
        const U64 l=left>phase?left-phase:0,r=std::min(mb,right-phase+1);
        auto start=std::lower_bound(B.begin(),B.end(),l),end=std::lower_bound(B.begin(),B.end(),r);count[0]+=end-start;
        for(auto it=start;it!=end;++it){
          const U64 k=a+ma*(U64(*it)+phase-delta);if(k<lo||k>hi)throw std::runtime_error("range endpoint");
          if(!zero[k%G0])continue;
          count[1]++;
          if(!one[k%G1])continue;
          count[2]++;
          if(!two[k%G2])continue;
          count[3]++;
          n=integer(k);n*=39936;n+=13313;
          mpz_tdiv_r(rem.get_mpz_t(),C.get_mpz_t(),n.get_mpz_t());
          if(rem==0)throw std::runtime_error("actual factor at k="+std::to_string(k)+" r="+n.get_str());
        }
      }
    }
    return count;
  }
};
int main(int argc,char**argv){
  if(argc!=5)throw std::runtime_error("arguments: first-A last-A low-k high-k");
  U32 a=std::stoul(argv[1]),b=std::stoul(argv[2]);U64 lo=std::stoull(argv[3]),hi=std::stoull(argv[4]);
  Sieve s;auto v=s.scan(a,b,lo,hi);
  std::cout<<"{\"firstA\":"<<a<<",\"lastA\":"<<b<<",\"low\":\""<<lo<<"\",\"high\":\""<<hi
           <<"\",\"merged\":"<<v[0]<<",\"after\":["<<v[1]<<","<<v[2]<<","<<v[3]<<"],\"divisions\":"<<v[3]<<",\"divisors\":[]}\n";
}
