#include "capacity-exclusion.hpp"
#include <array>
#include <fstream>
#include <map>
#include <numeric>
#include <stdexcept>

// The seven odd primes below 23 have already been proved compulsory.
constexpr int width = 307, period = 4849845, slots = 36, omitted = 23;
const std::set<int> fixed = {3,5,7,11,13,17,19};

struct Column {
  int prime, maximum = 0;
  std::vector<unsigned short> multiplicity;
  std::array<int, width+1> frequency{};
  explicit Column(int p) : prime(p), multiplicity(p) { frequency[0] = p; }
  void update(int n, int delta) {
    int r=n%prime, old=multiplicity[r], next=old+delta;
    multiplicity[r]=next;
    --frequency[old]; ++frequency[next];
    if (next>maximum) maximum=next;
    else if (frequency[maximum]==0) --maximum;
  }
};

class Window {
  std::vector<unsigned char> unit;
  std::vector<Column> columns;
  std::array<int,width+1> maxima{};
  int stock=0;
public:
  Window() : unit(period+width+1,1) {
    for (int p:fixed) for (unsigned i=0;i<unit.size();i+=p) unit[i]=0;
    for (int p=3;p<width;p+=2) if (prime(p)&&p!=omitted&&!fixed.count(p)) columns.emplace_back(p);
    maxima[0]=static_cast<int>(columns.size());
    for (int i=1;i<=width;++i) update(i,1);
  }
  void update(int n,int delta) {
    if (!unit[n]) return;
    stock+=delta;
    for (auto& col:columns) {
      --maxima[col.maximum]; col.update(n,delta); ++maxima[col.maximum];
    }
  }
  bool excluded() const {
    int bound=slots, room=slots;
    for(int hits=width;hits>=2&&room;--hits) {
      int use=std::min(room,maxima[hits]); bound+=use*(hits-1); room-=use;
    }
    return bound<stock;
  }
  std::vector<int> sites(int a) const {
    std::vector<int> v;
    for(int j=1;j<=width;++j) if(unit[a+j]) v.push_back(j);
    return v;
  }
};

struct Weights { int scale, margin; std::vector<int> values; };

void verify_weights(const Weights& proof, const std::vector<int>& sites) {
  if (proof.values.size()!=sites.size() || proof.scale<=0) throw std::runtime_error("bad weight header");
  for (int w:proof.values)
    if (w<0 || w>proof.scale) throw std::runtime_error("bad weight range");
  int margin=std::accumulate(proof.values.begin(),proof.values.end(),-slots*proof.scale);
  for (int p=3;p<width;p+=2) if(prime(p)&&p!=omitted&&!fixed.count(p)) {
    std::vector<int> bins(p);
    for (unsigned i=0;i<sites.size();++i) bins[sites[i]%p]+=proof.values[i];
    margin-=std::max(0,*std::max_element(bins.begin(),bins.end())-proof.scale);
  }
  if (margin!=proof.margin || margin<=0) throw std::runtime_error("non-strict weight certificate");
}

int main(int argc, char** argv) {
  if (argc!=3) return 1;
  std::ifstream input(argv[1]); std::ofstream phases(argv[2]); if (!input||!phases) return 1;
  std::map<int,Weights> certs;
  int a,scale,margin,count;
  while (input>>a>>scale>>margin>>count) {
    if (count<0 || count>width) return 1;
    Weights p{scale,margin,std::vector<int>(count)};
    for (int& w:p.values) if (!(input>>w)) return 1;
    if (!certs.emplace(a,p).second) return 1;
  }
  if (!input.eof()) return 1;
  Window window; Exclusion search(width,omitted,fixed);
  std::uint64_t states=0, full=0, survivors=0, heavy=0, reps=0, nontrivial=0;
  for(int phase=0;phase<period;++phase) {
    int mirror=(period-(phase+width+1)%period)%period;
    if (phase<=mirror) {
      ++reps; std::uint64_t steps=1;
      if (!window.excluded()) {
        ++survivors; const auto sites=window.sites(phase);
        auto it=certs.find(phase);
        if (it!=certs.end()) {
          verify_weights(it->second,sites); ++heavy;
        } else {
          std::uint64_t before=search.nodes;
          if (!search.impossible(sites,0,slots)) {
            std::cerr<<"surviving cover at phase "<<phase<<"\n";return 2;
          }
          steps=search.nodes-before;
        }
      }
      states+=steps; full+=steps*(phase==mirror?1:2);
      if(steps>1) { phases<<phase<<" "<<steps<<"\n"; ++nontrivial; }
    }
    window.update(phase+1,-1); window.update(phase+width+1,1);
  }
  if(heavy!=certs.size()) return 1;
  std::cout<<reps<<" "<<survivors<<" "<<heavy<<" "<<states<<" "<<full<<" "<<nontrivial<<"\n";
}
