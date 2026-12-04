#include "fixed_shift_core.tmp.hpp"
#include <fstream>

int main(int argc,char**argv) {
  if(argc!=5)return 2;
  int n=std::stoi(argv[1]);uint64_t k=std::stoull(argv[2]);modulus=std::stoull(argv[3]);
  if(n<1||n>(1<<22)||(modulus!=5&&modulus!=7))return 2;
  Poly a(2*n+1,0),b(2*n,0);a.back()=1;
  for(int i=0;i<2*n;++i)b[2*n-1-i]=F(letter(k+uint64_t(i)))%modulus;
  trim(b);vector<int> quotients;
  Mat m=hgcd(a,b,quotients);
  auto [c,d]=apply(m,a,b);
  if(deg(c)!=n||deg(m[1])>=n){
    std::cerr<<"Selected determinant vanishes modulo the requested prime.\n";return 3;
  }
  std::ofstream out(argv[4]);
  if(!out)return 2;
  out<<n<<" "<<k<<" "<<modulus<<"\n";
  for(const auto& row:m) {
    for(F x:row)out<<char('0'+x);
    out<<'\n';
  }
  return 0;
}
