// Search circular intervals in affine images of explicit modular Sidon sets.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
struct Base { std::string kind; int q, mod; std::vector<int> marks; };
struct Target { int m, gain; bool found = false; };
int main(int argc, char** argv) {
  if (argc != 4) return 2;
  std::ifstream input(argv[1]), requests(argv[2]);
  std::ofstream out(argv[3]);
  if (!input || !requests || !out) return 2;
  std::vector<Base> bases;
  std::vector<Target> targets;
  std::string kind;
  int q, mod, size, m, gain;
  while (input >> kind >> q >> mod >> size) {
    Base base{kind,q,mod,{}};
    for (int i=0; i<size; ++i) {
      int x;
      if (!(input>>x) || x<0 || x>=mod) return 2;
      base.marks.push_back(x);
    }
    if (!std::is_sorted(base.marks.begin(),base.marks.end())) return 2;
    bases.push_back(std::move(base));
  }
  while (requests >> m >> gain) targets.push_back({m,gain});
  if (!input.eof() || !requests.eof() || targets.empty() || bases.empty()) return 2;
  out << "gain,m,family,q,d,start,width\n";
  for (int d=1; ; ++d) {
    bool more=false;
    for (const auto& b : bases) {
      const int k=b.marks.size();
      auto eligible=[&](const Target& t){return !t.found && t.m<=k && t.m>=k-72;};
      if (2*d>b.mod || std::none_of(targets.begin(),targets.end(),eligible)) continue;
      more=true;
      if (std::gcd(d,b.mod)>1) continue;
      std::vector<int> xs;
      xs.reserve(2*k);
      for (const int x : b.marks) xs.push_back(static_cast<int>(int64_t(x)*d%b.mod));
      std::sort(xs.begin(),xs.end());
      for(int j=0;j<k;++j) xs.push_back(xs[j]+b.mod);
      for(auto& t:targets) if(eligible(t)) {
        int width=b.mod+1,start=-1;
        for(int j=0;j<k;++j) {
          int w=xs[j+t.m-1]-xs[j]+1;
          if(w<width){width=w;start=j;}
        }
        if(width<=(t.m-t.gain)*(t.m-t.gain)) {
          t.found=true;
          out<<t.gain<<','<<t.m<<','<<b.kind<<','<<b.q<<','<<d<<','<<start<<','<<width<<'\n';
        }
      }
    }
    if (!more) break;
  }
  int remain=0;
  for(const auto& t:targets) if(!t.found){std::cerr<<"uncovered "<<t.m<<" gain "<<t.gain<<'\n';++remain;}
  return remain>0 ? 1 : 0;
}
