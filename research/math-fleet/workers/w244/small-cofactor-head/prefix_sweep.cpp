#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Integer = std::int64_t;

int power(int base, int exp) {
  int result = 1;
  for (int j = 0; j < exp; ++j) result *= base;
  return result;
}

int main(int argc, char **argv) {
  if (argc != 4) return 1;
  const int places=std::atoi(argv[1]), largest=std::atoi(argv[2]), chunk=std::atoi(argv[3]);
  if (places < 3 || places > 8 || largest < 2 || largest > 6 || chunk < 1) return 1;
  const int unit=power(10,places-2);
  std::vector<int> product(10000), padded(10000);
  product[0]=1;
  for (int n=1; n<10000; ++n) product[n]=(n%10)*product[n/10];
  for (int n=1000; n<10000; ++n) padded[n]=product[n];
  auto digit_product=[&](int n) {
    return n<10000 ? product[n] : product[n/10000]*padded[n%10000];
  };
  int y;
  while (std::cin>>y) {
    std::vector<Integer> thresholds(largest+1);
    if (y < 10 || y > 99) return 2;
    for (int d=2;d<=largest;++d) if (!(std::cin>>thresholds[d])) return 2;
    Integer total_uncovered=0, first=-1, last=-1;
    std::vector<Integer> hit(largest+1), peaks(largest+1);
    // Each cofactor changes only at a multiple of q. Scan the exact
    // differences in blocks, retaining every possible leading prefix.
    for (int lo=y*unit; lo<(y+1)*unit; lo+=chunk) {
      int hi=std::min(lo+chunk,(y+1)*unit), size=hi-lo;
      std::vector<Integer> increments(size), heads(size);
      std::vector<bool> proved(size);
      Integer partial=0;
      for (int d=2;d<=largest;++d) {
        const int q_lower=d==2?1:power(10,d-1), upper=power(10,d);
        std::fill(increments.begin(),increments.end(),0);
        partial=0;
        for (int q=q_lower;q<upper;++q) {
          int v=lo/q;
          partial+=digit_product(v);
          for (Integer x=static_cast<Integer>(v+1)*q;x<hi;x+=q) {
            increments[x-lo]+=digit_product(v+1)-digit_product(v);
            ++v;
          }
        }
        for(int i=0;i<size;++i) {
          partial+=increments[i];
          heads[i]+=partial;
          peaks[d]=std::max(peaks[d],heads[i]);
          if(!proved[i] && heads[i]<=thresholds[d]) {proved[i]=true;++hit[d];}
        }
      }
      for (int i=0;i<size;++i) if(!proved[i]) {
        ++total_uncovered;
        if(first<0)first=lo+i;
        last=lo+i;
      }
    }
    std::cout<<y<<" "<<total_uncovered<<" "<<first<<" "<<last;
    for(int d=2;d<=largest;++d) std::cout<<" "<<hit[d]<<" "<<peaks[d];
    std::cout<<"\n"<<std::flush;
  }
}
