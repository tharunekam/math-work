// Independent, single-pass enumeration of the forty-small-prime extremizers.
// Shared input conventions and sliding-window sieve are defined in verify.cpp.
#define W388_OMIT_DIRECT_MAIN
#include "verify.cpp"

namespace {
struct ExtremalSearch {
  std::uint64_t nodes = 0;
  std::uint64_t solutions = 0;
  int phase;
  std::vector<std::pair<int, int>> selected;

  explicit ExtremalSearch(int a) : phase(a) {}

  void visit(const std::vector<int>& open, const std::vector<Need>& privateSets,
             unsigned index, int toChoose) {
    ++nodes;
    const int n = static_cast<int>(open.size());
    if (toChoose == 0) {
      if (n < 4) throw std::logic_error("unexpected rank-43 cover");
      if (n != 4) return;
      ++solutions;
      std::cout << "S " << phase;
      for (int p : fixed) std::cout << ' ' << p << ':' << (p - phase % p) % p;
      for (const auto& [p,r] : selected) std::cout << ' ' << p << ':' << r;
      std::cout << " /";
      for (int x : open) std::cout << ' ' << x;
      std::cout << '\n';
      return;
    }
    if (rest.size() - index < static_cast<unsigned>(toChoose) || n < 2*toChoose+4) return;
    std::vector<int> reserved;
    for (const Need& need : privateSets)
      if (need.sites.size() == 2) reserved.insert(reserved.end(),need.sites.begin(),need.sites.end());
    std::array<bool,width+1> canServe{};
    std::vector<int> first, later;
    for (unsigned j=index;j<rest.size();++j) {
      const Prime& q = rest[j];
      std::array<bool,width> forbidden{};
      std::vector<int> count(q.p);
      for (int x : reserved) forbidden[q.residue[x]] = true;
      for (int x : open) if (!forbidden[q.residue[x]]) ++count[q.residue[x]];
      const int best = *std::max_element(count.begin(),count.end());
      if (best >= 2)
        for (int x : open) if (count[q.residue[x]] >= 2) canServe[x] = true;
      if (j==index) first = std::move(count);
      else later.push_back(best);
    }
    if (std::count_if(open.begin(),open.end(),[&](int x){return !canServe[x];}) > 4) return;
    std::sort(later.begin(),later.end(),std::greater<int>());
    if (toChoose>1 && later[toChoose-2]<2) return;
    const int cap = std::accumulate(later.begin(),later.begin()+(toChoose-1),4);
    const int skip = later.size() >= static_cast<unsigned>(toChoose) ? later[toChoose-1] : 0;
    const Prime& q = rest[index];
    if (cap+std::max(skip,*std::max_element(first.begin(),first.end()))<n) return;
    for (int r=q.p-1;r>=0;--r) {
      if (first[r]<2 || cap+first[r]<n) continue;
      bool allowed = true;
      std::vector<Need> nextNeeds;
      for (const Need& need : privateSets) {
        Need next{2,{}};
        for (int x : need.sites) if (q.residue[x]!=r) next.sites.push_back(x);
        if (next.sites.size()<2) {allowed=false;break;}
        nextNeeds.push_back(std::move(next));
      }
      if (!allowed) continue;
      std::vector<int> nextOpen;
      Need privateHere{2,{}};
      for (int x : open) (q.residue[x]==r ? privateHere.sites : nextOpen).push_back(x);
      nextNeeds.push_back(std::move(privateHere));
      selected.emplace_back(q.p,r);
      visit(nextOpen,nextNeeds,index+1,toChoose-1);
      selected.pop_back();
    }
    if (q.p!=23 && q.p!=29 && skip>=2 && cap+skip>=n)
      visit(open,privateSets,index+1,toChoose);
  }

  void run() {
    std::vector<Need> needs(fixed.size(),Need{2,{}});
    std::vector<int> open;
    for (int x=1;x<=width;++x) {
      int count=0; unsigned owner=0;
      for (unsigned i=0;i<fixed.size();++i) if ((phase+x)%fixed[i]==0) {++count;owner=i;}
      if (count==0) open.push_back(x);
      if (count==1) needs[owner].sites.push_back(x);
    }
    for (const auto& need : needs) if (need.sites.size()<2) return;
    visit(open,needs,0,32);
  }
};
}

int main() {
  Window window(0,period);
  std::uint64_t representatives=0,candidates=0,solutions=0,nodes=0;
  for (int phase=0;phase<period;++phase) {
    if (phase<=(period-(phase+width+1)%period)%period) {
      ++representatives;
      if (!window.excluded(32)) {
        ++candidates;
        ExtremalSearch scan(phase);
        scan.run();
        solutions+=scan.solutions;
        nodes+=scan.nodes;
      }
    }
    window.change(phase+1,-1);
    window.change(phase+width+1,1);
  }
  std::cout<<"T "<<representatives<<' '<<candidates<<' '<<solutions<<' '<<nodes<<'\n';
  return representatives==2424923 && candidates==160669 && solutions==1 ? 0 : 1;
}
