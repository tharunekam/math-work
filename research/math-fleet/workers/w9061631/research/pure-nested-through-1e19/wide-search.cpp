#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
using u64 = std::uint64_t;
using u128 = __uint128_t;

int main(int argc,char** argv) {
  if(argc != 3) return 2;
  std::ifstream input(argv[1]);
  std::ofstream output(argv[2]);
  if(!input || !output) return 3;
  u64 k;
  while(input >> k) {
    const u128 p = u128(278460)*k+1;
    unsigned found_s=0, found_d=0;
    for(unsigned s=1;s<=2000 && found_s==0;++s) {
      const u128 n=u128(s)*p+1;
      for(unsigned t=1;t<=2000;++t) {
        const unsigned d=5*s*t-1;
        if(n%d==0) {
          found_s=s;
          found_d=d;
          break;
        }
      }
    }
    output << k << ' ' << found_s << ' ' << found_d << '\n';
  }
  return input.eof() ? 0 : 4;
}
