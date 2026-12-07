// Compile: c++ -O3 -std=c++20 family_search.cpp -o family_search
// Input rows are hexadecimal inventory, decimal square side, and 0/1 novel.
// Output one TSV record per (anchor, admissible residual); zero residual is
// a complete system of squares. Run disjoint half-open anchor ranges to resume.
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

struct Mask {
  std::array<uint64_t, 3> w{};
  bool conflicts(const Mask& x) const {
    return (w[0]&x.w[0]) || (w[1]&x.w[1]) || (w[2]&x.w[2]);
  }
  Mask joined(const Mask& x) const {
    return {{w[0]|x.w[0], w[1]|x.w[1], w[2]|x.w[2]}};
  }
  Mask removed(const Mask& x) const {
    return {{w[0]&~x.w[0], w[1]&~x.w[1], w[2]&~x.w[2]}};
  }
  bool bit(int at) const { return (w[at/64] >> (at%64)) & 1; }
  int count() const { return std::popcount(w[0])+std::popcount(w[1])+std::popcount(w[2]); }
  int peak() const {
    for(int j=2; j>=0; --j) if(w[j]) return 64*j+64-std::countl_zero(w[j]);
    return 0;
  }
  std::string hex() const {
    static const char digits[]="0123456789abcdef";
    std::string result;
    for(int j=(peak()+3)/4-1; j>=0; --j)
      result += digits[(w[j/16]>>(4*(j%16)))&15];
    return result.empty() ? "0" : result;
  }
  static Mask read(const std::string& s){
    Mask value;
    if(s.size()>40) throw std::runtime_error("inventory exceeds 160 labels");
    for(char c:s){
      const int x= c>='0'&&c<='9' ? c-'0' : c>='a'&&c<='f' ? c-'a'+10 : -1;
      if(x<0)throw std::runtime_error("invalid hexadecimal inventory");
      value.w[2]=(value.w[2]<<4)|(value.w[1]>>60);
      value.w[1]=(value.w[1]<<4)|(value.w[0]>>60);
      value.w[0]=(value.w[0]<<4)|x;
    }
    return value;
  }
};

struct Square { Mask mask; int side, peak, count; bool novel; };
struct Shape { int n, side; };
struct Search {
  int low, high, max_left;
  std::vector<Square> squares;
  std::vector<int> anchors, stack;
  std::vector<Mask> prefixes;
  std::vector<std::vector<Shape>> by_area;
  std::unordered_set<std::string> results;
  uint64_t nodes=0, examined=0, cuts=0;

  Search(int lo,int hi,int limit):low(lo),high(hi),max_left(limit),prefixes(hi+1),
      by_area(hi*(hi+1)*(hi+2)/3+1) {
    if(lo<1||hi>160||lo>hi||limit<0)throw std::invalid_argument("invalid search range");
    for(int n=1;n<=hi;n++){
      prefixes[n]=prefixes[n-1];prefixes[n].w[(n-1)/64]|=uint64_t{1}<<((n-1)%64);
      if(n<low)continue;
      const int area=n*(n+1)*(n+2)/3;
      for(int s=0;s*s<area;s+=2)by_area[area-s*s].push_back({n,s});
    }
  }
  void load(const char* file){
    std::ifstream input(file);
    if(!input)throw std::runtime_error("cannot open inventory input");
    std::string h;int side,novel;
    while(input>>h>>side>>novel){
      Mask m=Mask::read(h);if(m.peak()>high)continue;
      if(novel)anchors.push_back(static_cast<int>(squares.size()));
      squares.push_back({m,side,m.peak(),m.count(),bool(novel)});
    }
    if(!input.eof())throw std::runtime_error("malformed inventory input");
  }
  int cap(const Mask& used,const std::vector<int>& available,int limit,int peak){
    Mask possible=used;
    for(int i:available)if(squares[i].peak<=limit)possible=possible.joined(squares[i].mask);
    int missing=0;
    for(int k=0;k<limit;k++)if(!possible.bit(k)&&++missing>max_left)
      return k>=std::max(peak,low)?k:0;
    return limit;
  }
  void report(const Mask& used,int size,int peak,int area,int limit){
    if(area>=static_cast<int>(by_area.size()))return;
    for(auto [n,side]:by_area[area]){
      if(n<peak||n>limit||n-size>max_left)continue;
      const Mask left=prefixes[n].removed(used);
      if(side==0?left.peak()!=0:left.peak()>=side)continue;
      const std::string hex=left.hex();
      if(!results.insert(hex).second&&side>0)continue;
      std::cout<<"R\t"<<n<<"\t"<<side<<"\t"<<left.count()<<"\t"<<hex;
      for(int i:stack)std::cout<<'\t'<<squares[i].mask.hex();
      std::cout<<'\n';
    }
  }
  void descend(const Mask& used,int count,int peak,int area,const std::vector<int>& pool,int limit){
    const int upper=cap(used,pool,limit,peak);
    if(!upper){++cuts;return;}
    for(size_t j=0;j<pool.size();++j){
      const int i=pool[j];const auto& s=squares[i];
      if(s.peak>upper)continue;
      const Mask m=used.joined(s.mask);
      const int pk=std::max(peak,s.peak),q=area+s.side*s.side;
      ++nodes;stack.push_back(i);report(m,count+s.count,pk,q,upper);
      std::vector<int> tail;
      for(size_t k=j+1;k<pool.size();++k){
        const int candidate=pool[k];++examined;
        if(squares[candidate].peak<=upper&&!s.mask.conflicts(squares[candidate].mask))
          tail.push_back(candidate);
      }
      if(!tail.empty())descend(m,count+s.count,pk,q,tail,upper);
      stack.pop_back();
    }
  }
  void run(int start,int end,int stride){
    if(start<0||end<start||stride<1)throw std::invalid_argument("invalid anchor partition");
    for(int j=start;j<std::min(end,static_cast<int>(anchors.size()));j+=stride){
      const int id=anchors[j];const auto& s=squares[id];stack={id};results.clear();
      std::vector<int> others;
      for(size_t k=0;k<squares.size();k++)if(!s.mask.conflicts(squares[k].mask))others.push_back(k);
      nodes=examined=cuts=0;descend(s.mask,s.count,s.peak,s.side*s.side,others,high);
      std::cout<<"A\t"<<j<<"\t"<<s.mask.hex()<<"\t"<<others.size()<<"\t"<<nodes<<"\t"<<examined<<"\t"<<cuts<<"\n"<<std::flush;
    }
  }
};
int main(int argc,char** argv){
  if(argc!=7&&argc!=8){std::cerr<<"usage: family_search rows.tsv firstN lastN maxResidual anchorStart anchorEnd [stride]\n";return 2;}
  try{Search run(std::stoi(argv[2]),std::stoi(argv[3]),std::stoi(argv[4]));
    run.load(argv[1]);run.run(std::stoi(argv[5]),std::stoi(argv[6]),argc==8?std::stoi(argv[7]):1);}
  catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
