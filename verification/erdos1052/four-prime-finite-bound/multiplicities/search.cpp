#include <cstdint>
#include <cstdlib>
#include <iostream>
using U = std::uint64_t;
U powmod(U b, U e, U m) {
  U a = 1;
  while (e) {
    if (e & 1) a = static_cast<unsigned __int128>(a) * b % m;
    b = static_cast<unsigned __int128>(b) * b % m;
    e >>= 1;
  }
  return a;
}
int main(int argc, char** argv) {
  if (argc != 4) return 2;
  const U d = std::strtoull(argv[1],nullptr,10), lo=std::strtoull(argv[2],nullptr,10), hi=std::strtoull(argv[3],nullptr,10);
  unsigned hits=0;
  for (U h=lo; h<=hi; ++h) {
    U q=4*d*h+1;
    if (!(q%3) || !(q%5) || !(q%7) || !(q%11) || !(q%13) || !(q%17) || !(q%19) || !(q%23) || !(q%29) || !(q%31)) continue;
    if (powmod(4,d,q)==q-1) {
      std::cout << "divisor " << d << " " << h << " " << q << std::endl;
      ++hits;
    }
  }
  std::cout << "complete " << d << " " << lo << " " << hi << " " << hits << std::endl;
}
