#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using U = __uint128_t;
constexpr uint64_t M = 13440;  // twice 64*3*5*7
constexpr uint64_t Q = 46189;  // 11*13*17*19
constexpr U CAP = U(1) << 120;

std::string str(U x) {
  if (!x) return "0";
  std::string s;
  while (x) { s.push_back('0' + x % 10); x /= 10; }
  std::reverse(s.begin(),s.end()); return s;
}

uint64_t sqrt_floor(U x) {
  uint64_t r = static_cast<uint64_t>(sqrtl(static_cast<long double>(x)));
  while (U(r)*r > x) --r;
  while (U(r+1)*(r+1) <= x) ++r;
  return r;
}

int main(int argc, char **argv) {
  if (argc != 4 && argc != 5) { std::cerr << "search B_MAX C_MAX ODD_EXP_MAX [P=3]\n"; return 1; }
  uint64_t B=std::stoull(argv[1]), Cmax=std::stoull(argv[2]);
  unsigned E=std::stoul(argv[3]);
  unsigned P=argc==5?std::stoul(argv[4]):3;
  if(P<3 || P>101 || P%2==0) return 1;
  auto fits=[&](uint64_t b){ U z=1; for(unsigned j=0;j<P;++j){if(z>CAP/b)return false;z*=b;}return true;};
  uint64_t lo=1,hi=B;while(lo<hi){uint64_t mid=lo+(hi-lo+1)/2;if(fits(mid))lo=mid;else hi=mid-1;} B=lo;
  auto power=[&](uint64_t b){U z=1;for(unsigned j=0;j<P;++j)z*=b;return z;};
  if (B<3 || B>1000000000ULL || Cmax<3 || Cmax>1000000 || E<7 || E>101) return 1;
  std::vector<unsigned char> twiceSquare(M), square(Q);
  for (uint64_t a=0;a<M;++a) twiceSquare[(2*a*a)%M]=1;
  for (uint64_t a=0;a<Q;++a) square[(a*a)%Q]=1;
  for (uint64_t a=0;a<10000;++a) {
    assert(sqrt_floor(U(a)*a)==a);
    if(a>0) assert(sqrt_floor(U(a)*a-1)==a-1);
  }
  uint64_t tested=0, rows=0, hits=0;
  auto start=std::chrono::steady_clock::now();
  auto check=[&](U twiceA2, uint64_t b, uint64_t c, unsigned e, const char* kind) {
    ++tested;
    if (!twiceA2 || twiceA2%2) return;
    U a2=twiceA2/2;
    if(!square[uint64_t(a2%Q)]) return;
    uint64_t a=sqrt_floor(a2);
    if(a<=1 || U(a)*a!=a2 || std::gcd(b,c)!=1) return;
    // Integer gcd gives a sufficient, independently checked Gaussian norm criterion.
    if(std::gcd(a,b)!=1 || std::gcd(a,c)!=1) return;
    ++hits;
    std::cout << "{\"kind\":\"" <<kind<<"\",\"a\":\""<<a<<"\",\"b\":\""<<b
              <<"\",\"c\":\""<<c<<"\",\"p\":"<<P<<",\"q\":"<<e<<"}\n" << std::flush;
  };
  for (unsigned e=std::max(P,P==3?7U:5U);e<=E;e+=2) for(uint64_t c=3;c<=Cmax;c+=2) {
    U cp=1; bool bounded=true;
    for(unsigned j=0;j<e;++j) {
      if(cp>CAP/c){bounded=false;break;} cp*=c;
    }
    if(!bounded) break;
    ++rows;
    const uint64_t cm=uint64_t(cp%M);
    for(uint64_t residue=1;residue<M;residue+=2) {
      uint64_t rm=1;for(unsigned j=0;j<P;++j)rm=(rm*residue)%M;
      bool sum=twiceSquare[(rm+cm)%M];
      bool plus=twiceSquare[(rm+M-cm)%M];
      bool minus=twiceSquare[(cm+M-rm)%M];
      if(!sum&&!plus&&!minus) continue;
      uint64_t b=residue;
      if(b<3) b+=M;
      for(;b<=B;b+=M) {
        U b3=power(b);
        if(sum) check(b3+cp,b,c,e,"sum");
        if(b3>cp && plus) check(b3-cp,b,c,e,"bp_minus_cq");
        if(cp>b3 && minus) check(cp-b3,b,c,e,"cq_minus_bp");
      }
    }
    if(rows%100==0) {
      double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
      std::cerr << "{\"rows\":"<<rows<<",\"filtered_tests\":"<<tested<<",\"hits\":"<<hits<<",\"seconds\":"<<seconds<<"}\n";
    }
  }
  double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
  std::cerr << "{\"complete\":true,\"B\":"<<B<<",\"Cmax\":"<<Cmax<<",\"E\":"<<E<<",\"rows\":"<<rows<<",\"filtered_tests\":"<<tested<<",\"hits\":"<<hits<<",\"seconds\":"<<seconds<<"}\n";
}
