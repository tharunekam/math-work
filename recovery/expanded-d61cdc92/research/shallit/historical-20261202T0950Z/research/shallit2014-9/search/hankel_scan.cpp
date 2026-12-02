// Exact arithmetic modulo 2^61-1. A modular zero is only a candidate.
// Stop at the first row containing a modular zero, before it is used as a divisor.
#include <algorithm>
#include <chrono>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U = std::uint64_t;
constexpr U P = (U(1) << 61) - 1;
inline U mul(U a, U b) {
    __uint128_t z = __uint128_t(a) * b;
    U x = U(z & P) + U(z >> 61);
    return x >= P ? x - P : x;
}
inline U sub(U a, U b) { return a >= b ? a-b : P-(b-a); }
U power(U a, U e) { U r=1; for(;e;e>>=1,a=mul(a,a)) if(e&1)r=mul(r,a); return r; }
int main(int argc, char** argv) {
  try {
    if(argc < 2 || argc > 4) throw std::runtime_error("usage: hankel_scan INPUT [MAX_ORDER] [DUMP_ROWS]");
    std::ifstream f(argv[1]);
    if(!f) throw std::runtime_error("cannot open input");
    std::vector<U> prev, prev2;
    std::string token;
    while(f >> token) {
      U x=0;
      auto parsed=std::from_chars(token.data(),token.data()+token.size(),x);
      if(parsed.ec!=std::errc{} || parsed.ptr!=token.data()+token.size() || x>=P)
        throw std::runtime_error("input must be an integer in [0,p)");
      prev.push_back(x);
    }
    if(!f.eof()) throw std::runtime_error("invalid input token");
    std::size_t L=prev.size();
    if(!L) throw std::runtime_error("empty input");
    std::size_t max_order=argc>=3?std::stoull(argv[2]):(L+1)/2;
    if(max_order==0) throw std::runtime_error("maximum order must be positive");
    max_order=std::min(max_order,(L+1)/2);
    bool dump=argc>=4 && std::string(argv[3])=="1";
    prev2.assign(L+2,1);
    std::vector<U> pref(L+1), next(L);
    auto start=std::chrono::steady_clock::now();
    std::uint64_t checked=0;
    for(std::size_t k=0;k<L;++k) {
      ++checked;
      if(dump) std::cout << "{\"order\":1,\"offset\":"<<k<<",\"residue\":"<<prev[k]<<"}\n";
      if(prev[k]==0) {std::cout<<"{\"status\":\"modular_zero\",\"order\":1,\"offset\":"<<k<<"}\n";return 2;}
    }
    for(std::size_t n=2;n<=max_order;++n) {
      std::size_t count=L-2*n+2;
      pref[0]=1;
      for(std::size_t k=0;k<count;++k) {
        if(prev2[k+2]==0) throw std::runtime_error("zero denominator invariant violated");
        pref[k+1]=mul(pref[k],prev2[k+2]);
      }
      U inv=power(pref[count],P-2);
      if(mul(pref[count],inv)!=1) throw std::runtime_error("batch inverse verification failed");
      std::size_t zeros=0;
      for(std::size_t k=count;k-->0;) {
        U invden=mul(inv,pref[k]);
        inv=mul(inv,prev2[k+2]);
        U numerator=sub(mul(prev[k],prev[k+2]),mul(prev[k+1],prev[k+1]));
        next[k]=mul(numerator,invden);
        if(dump) std::cout<<"{\"order\":"<<n<<",\"offset\":"<<k<<",\"residue\":"<<next[k]<<"}\n";
        if(next[k]==0) {
          ++zeros;
          std::cout<<"{\"status\":\"modular_zero\",\"order\":"<<n<<",\"offset\":"<<k<<"}\n";
        }
      }
      checked+=count;
      if(zeros) {std::cout<<"{\"status\":\"stopped_before_zero_division\",\"order\":"<<n<<",\"zeros\":"<<zeros<<",\"checked\":"<<checked<<"}\n";return 2;}
      prev2.swap(prev);prev.swap(next);
      if(n%256==0 || n==max_order) {
        double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        std::cout<<"{\"status\":\"progress\",\"order\":"<<n<<",\"checked\":"<<checked<<",\"seconds\":"<<sec<<"}\n"<<std::flush;
      }
    }
    std::cout<<"{\"status\":\"all_scanned_nonzero_mod_prime\",\"prime\":"<<P<<",\"prefix_length\":"<<L<<",\"max_order\":"<<max_order<<",\"checked\":"<<checked<<"}\n";
    return 0;
  } catch(const std::exception& e) {std::cerr<<e.what()<<"\n";return 1;}
}
