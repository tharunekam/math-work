// Enumerate the exact fine proof tree inside one already registered frontier node.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Nat = unsigned __int128;
using Count = std::uint64_t;
using std::size_t;

Nat decimal(const std::string& s) {
  Nat x = 0;
  for (char c : s) {
    if (c < '0' || c > '9') throw std::runtime_error("invalid natural number");
    x = x * 10 + (c - '0');
  }
  return x;
}
std::string digits(Nat x) {
  if (x == 0) return "0";
  std::string out;
  while (x) {
    out.push_back(static_cast<char>('0' + static_cast<int>(x % 10)));
    x /= 10;
  }
  std::reverse(out.begin(), out.end());
  return out;
}

struct Node {
  unsigned i, k;
  Nat acc;
  Count weight;
  int include, skip;
};
struct Compiler {
  const Nat limit = decimal("135348706568394578370909472054918317780");
  std::vector<unsigned> primes;
  std::vector<std::array<Nat,26>> minima;
  std::vector<Node> nodes;
  Count leaf_size;
  explicit Compiler(Count leaf_size) : leaf_size(leaf_size) {
    for (unsigned n=2;n<=5694;++n) {
      bool is_prime = true;
      for (unsigned p : primes) {
        if (p*p>n) break;
        if (n%p==0) { is_prime=false; break; }
      }
      if (is_prime) primes.push_back(n);
    }
    if (primes.size()!=750) throw std::runtime_error("prime table size");
    minima.resize(primes.size());
    for (size_t i=0;i<primes.size();++i) {
      minima[i][0]=1;
      for (unsigned k=1;k<=25;++k) {
        if (i+k>primes.size() || minima[i][k-1]>limit/primes[i+k-1])
          minima[i][k]=limit+1;
        else minima[i][k]=minima[i][k-1]*primes[i+k-1];
      }
    }
  }
  Count weight(unsigned i, unsigned k, Nat remaining) const {
    if (!k) return static_cast<Count>(remaining);
    if (i+k>primes.size() || minima[i][k]>remaining) return 0;
    Count result=0;
    if (k==1) {
      for (size_t j=i;j<primes.size() && primes[j]<=remaining;++j)
        result+=static_cast<Count>(remaining/primes[j]);
      return result;
    }
    for (size_t j=i;j+k<=primes.size() && minima[j][k]<=remaining;++j)
      result+=weight(j+1,k-1,remaining/primes[j]);
    return result;
  }
  int build(unsigned i,unsigned k,Nat acc,Nat remaining,Count w) {
    int include=-1,skip=-1;
    if (w>leaf_size) {
      if (k==0 || i>=primes.size()) throw std::runtime_error("non-splittable heavy leaf");
      const Count excluded=weight(i+1,k,remaining);
      if (excluded>w) throw std::runtime_error("subtree overflow");
      include=build(i+1,k-1,acc*primes[i],remaining/primes[i],w-excluded);
      skip=build(i+1,k,acc,remaining,excluded);
    }
    int id=static_cast<int>(nodes.size());
    nodes.push_back({i,k,acc,w,include,skip});
    return id;
  }
};
int main(int argc,char** argv) {
  if (argc!=6) return 2;
  unsigned i=std::stoul(argv[1]),k=std::stoul(argv[2]);
  Nat acc=decimal(argv[3]);
  Count expected=std::stoull(argv[4]),leaf_width=std::stoull(argv[5]);
  Compiler c(leaf_width);
  Nat remaining=c.limit/acc;
  if (c.weight(i,k,remaining)!=expected) throw std::runtime_error("outer count mismatch");
  int root=c.build(i,k,acc,remaining,expected);
  Count checksum=0;
  for (int n=0;n<=root;++n) {
    const auto& t=c.nodes[n];
    if (t.include<0) checksum+=t.weight;
    std::cout<<n<<' '<<t.i<<' '<<t.k<<' '<<digits(t.acc)<<' '<<t.weight<<' '
             <<t.include<<' '<<t.skip<<' '<<(t.i<c.primes.size()?c.primes[t.i]:0)<<'\n';
  }
  if (checksum!=expected) throw std::runtime_error("fine tree count mismatch");
}
