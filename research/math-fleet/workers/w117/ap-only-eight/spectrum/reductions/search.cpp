// Exact search for a red hitting set of all positive clauses, avoiding
// negative unit, pair, and triple constraints. Unassigned cells may stay blue.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
template<int words> struct Bits {
  std::array<Word, words> a{};
  void put(int i) { a[i/64] |= Word(1) << (i%64); }
  void drop(int i) { a[i/64] &= ~(Word(1) << (i%64)); }
  bool has(int i) const { return a[i/64] & (Word(1) << (i%64)); }
  template<class F> void each(F f) const {
    for (int w=0; w<words; ++w) for (Word v=a[w]; v; v&=v-1) f(64*w+std::countr_zero(v));
  }
};
constexpr int N=278, EW=40, VW=5;
using Cells=Bits<VW>;
using Edges=Bits<EW>;
struct State { Cells free,red; Edges needed; };
struct Option { int cell, score; };
struct Frame { int edge; std::vector<Option> opts; int chosen; };
struct Negative { std::vector<int> lits; int w0=0,w1=1; };


std::ofstream proof("hitting-certificate.bin",std::ios::binary);
#ifndef W117_PROOF_WORD_LIMIT
#define W117_PROOF_WORD_LIMIT 3000000
#endif
constexpr unsigned proof_word_limit = W117_PROOF_WORD_LIMIT;
unsigned proof_words=0;
void write_step(int edge) {
  if(edge<0)return;
  ++proof_words;
  unsigned id=edge+1;
  proof.put(char(id&255));proof.put(char(id>>8));
}
class Search {
  int n=0;
  std::vector<Cells> edges;
  std::vector<std::vector<int>> input_clauses;
  std::array<Edges,N> contains{};
  std::array<Cells,N> bad_pair{};
  std::array<std::array<std::vector<short>,N>,N> bad_third{};
  Cells forced_blue;
  std::vector<Negative> neg;
  std::array<std::vector<int>,N> watched{};
  std::vector<Frame> frames;
  std::vector<std::pair<int,int>> replay;
  std::vector<int> assumptions;
  bool replay_mode=false;
  std::uint64_t neg_forced=0;
  // Watched non-red positions can persist across backtracking: undoing reds
  // restores candidates. Only a new red can invalidate an existing watch.
  bool update_neg(State& s, int v) {
    auto& list=watched[v];
    size_t write=0;
    bool ok=true;
    for(size_t i=0;i<list.size();++i) {
      const int id=list[i];auto& e=neg[id];
      int wi=e.lits[e.w0]==v ? e.w0:e.w1;
      int oi=wi==e.w0?e.w1:e.w0, other=e.lits[oi];
      if(other==v)throw std::logic_error("invalid same watch");
      if(!ok || (!s.free.has(other)&&!s.red.has(other))) {list[write++]=id;continue;}
      int replacement=-1;
      for(int j=0;j<int(e.lits.size());++j)
        if(j!=oi&&j!=wi&&!s.red.has(e.lits[j])){replacement=j;break;}
      if(replacement!=-1) {
        if(wi==e.w0)e.w0=replacement;else e.w1=replacement;
        watched[e.lits[replacement]].push_back(id);
      } else {
        list[write++]=id;
        if(s.red.has(other))ok=false;
        else if(s.free.has(other)){s.free.drop(other);++neg_forced;}
      }
    }
    list.resize(write);return ok;
  }
  void dump_frontier() const {
    std::ofstream out("last-frontier.json");
    out<<"{\"assumptions\":[";
    for(size_t k=0;k<assumptions.size();++k){if(k)out<<",";out<<assumptions[k];}
    out<<"],\"frames\":[";
    for(size_t d=0;d<frames.size();++d){
      if(d)out<<",";
      const auto&f=frames[d];out<<"{\"edge\":"<<f.edge<<",\"chosen\":"<<f.chosen<<",\"candidates\":[";
      for(size_t j=0;j<f.opts.size();++j){if(j)out<<",";out<<f.opts[j].cell+1;}
      out<<"]}";
    }
    out<<"]}\n";
  }
  int max_sec;
  std::chrono::steady_clock::time_point start;
  std::uint64_t calls=0, split=0, units=0, killed=0, next_report=200000;
  std::vector<std::pair<int,int>> branch_info;
  bool timeout=false;

  bool place(State& s,int v) {
    if (!s.free.has(v)) throw std::logic_error("cannot choose unavailable red");
    for (int w=0;w<EW;++w) s.needed.a[w] &= ~contains[v].a[w];
    for (int w=0;w<VW;++w) s.free.a[w] &= ~bad_pair[v].a[w];
    s.red.each([&](int u){for (int t:bad_third[v][u]) s.free.drop(t);});
    s.free.drop(v);
    s.red.put(v);
    return update_neg(s,v);
  }
  int minimum(const State& s,int& size) const {
    int selected=-1; size=N+1;
    for (int w=0;w<EW;++w) {
      for (Word q=s.needed.a[w];q;q&=q-1) {
        int id=64*w+std::countr_zero(q), nb=0;
        const auto& e=edges[id];
        for (int k=0;k<VW;++k) nb+=std::popcount(e.a[k]&s.free.a[k]);
        if(nb<size) {size=nb;selected=id;if(!nb)return id;}
      }
    }
    return selected;
  }
  void verify_model(const Cells& red) const {
    for (const auto& c:input_clauses) {
      bool satisfied=false;
      for(int v:c) if(red.has(std::abs(v)-1)==(v>0)) {satisfied=true;break;}
      if(!satisfied) throw std::logic_error("invalid completed model");
    }
  }
  double elapsed() const {return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();}
  void report() const {
    std::cout<<"seconds "<<elapsed()<<" nodes "<<calls<<" splits "<<split<<" forced_red "<<units<<" motif_exclusions "<<neg_forced<<" empty_edges "<<killed<<" path";
    for (auto [cell,k]:branch_info) std::cout<<" "<<cell+1<<":"<<k;
    std::cout<<"\n"<<std::flush;
  }
  bool dfs(State s) {
    ++calls;
    if(replay_mode && frames.size()==replay.size()) {dump_frontier();timeout=true;return false;}
    if(calls>=next_report) {report();next_report+=200000;}
    if((calls%1024==0) && elapsed()>=max_sec) {dump_frontier();timeout=true;return false;}
    int edge,size;
    for (;;) {
      edge=minimum(s,size);
      if(edge>=0 && proof_words>=proof_word_limit) {
        dump_frontier();
        timeout=true;
        std::cout<<"bounded proof output limit "<<proof_word_limit<<" words\n";
        return false;
      }
      write_step(edge);
      if (edge<0) {verify_model(s.red);std::cout<<"model red";s.red.each([](int v){std::cout<<" "<<v+1;});std::cout<<"\n";return true;}
      if (!size) {++killed;return false;}
      if (size!=1) break;
      int v=-1;edges[edge].each([&](int t){if(s.free.has(t))v=t;});
      if(!place(s,v)){++killed;return false;}++units;
    }
    std::vector<Option> opts;
    edges[edge].each([&](int v){
        if(!s.free.has(v))return;
        int coverage=0;for(int w=0;w<EW;++w)coverage+=std::popcount(contains[v].a[w]&s.needed.a[w]);
        opts.push_back({v,coverage});});
    // A later child explicitly excludes every earlier candidate, partitioning models.
    std::sort(opts.begin(),opts.end(),[](auto l,auto r){return l.cell<r.cell;});
    ++split;
    int num=0;
    for (auto o:opts) {
      if(replay_mode && num<replay.at(frames.size()).second){s.free.drop(o.cell);++num;continue;}
      if(replay_mode && replay.at(frames.size())!=std::make_pair(o.cell,num))throw std::logic_error("replay divergent");
      State child=s;
      if(!place(child,o.cell)){s.free.drop(o.cell);++num;continue;}
      frames.push_back({edge,opts,num});branch_info.emplace_back(o.cell,num++);
      if(dfs(child)) return true;
      if(timeout)return false;
      branch_info.pop_back();frames.pop_back();
      s.free.drop(o.cell);
    }
    return false;
  }
public:
  explicit Search(int sec):max_sec(sec){}
  void resume_mode(const std::string& type,const std::string& file) {
    std::ifstream in(file);if(!in)throw std::runtime_error("mode file");
    if(type=="cube"){int l;while(in>>l)assumptions.push_back(l);}
    else if(type=="replay"){int v,i;char colon;while(in>>v>>colon>>i){if(colon!=':')throw std::runtime_error("bad path");replay.emplace_back(v-1,i);}replay_mode=true;}
    else throw std::runtime_error("unknown mode");
  }
  void load(const std::string& file) {
    std::ifstream in(file);if(!in)throw std::runtime_error("input");
    std::string line;int declared=0,read=0;
    while(std::getline(in,line)) {
      if(line.empty()||line[0]=='c')continue;
      std::istringstream ss(line);
      if(line[0]=='p') {std::string p,f;ss>>p>>f>>n>>declared;if(f!="cnf"||n<1||n>N)throw std::runtime_error("header");continue;}
      ++read;std::vector<int> c;int l;
      while(ss>>l && l) {if(std::abs(l)>n)throw std::runtime_error("variable range");c.push_back(l);}
      if(c.empty()||l!=0)throw std::runtime_error("clause");
      input_clauses.push_back(c);
      if(std::all_of(c.begin(),c.end(),[](int t){return t>0;})){
        int i=edges.size();if(i>=64*EW)throw std::runtime_error("too many positive edges");
        Cells e;for(int literal:c){e.put(literal-1);contains[literal-1].put(i);}edges.push_back(e);continue;
      }
      if(!std::all_of(c.begin(),c.end(),[](int t){return t<0;})||c.size()>17)throw std::runtime_error("unsupported signed clause");
      for(int& t:c)t=-t-1;
      if(c.size()==1){forced_blue.put(c[0]);continue;}
      if(c.size()==2){bad_pair[c[0]].put(c[1]);bad_pair[c[1]].put(c[0]);continue;}
      if(c.size()>3){int id=neg.size();neg.push_back({c,0,1});watched[c[0]].push_back(id);watched[c[1]].push_back(id);continue;}
      for(int i=0;i<3;++i)for(int j=0;j<3;++j)if(i!=j)bad_third[c[i]][c[j]].push_back(c[3-i-j]);
    }
    if(read!=declared)throw std::runtime_error("clause count");
  }
  int run() {
    State s;for(int i=0;i<n;++i)if(!forced_blue.has(i))s.free.put(i);
    for(int i=0;i<int(edges.size());++i)s.needed.put(i);
    start=std::chrono::steady_clock::now();
    for(int l:assumptions) if(l<0){if(-l>n)throw std::runtime_error("bad cube");s.free.drop(-l-1);}
    for(int l:assumptions) if(l>0){if(l>n)throw std::runtime_error("bad cube");if(!s.free.has(l-1)||!place(s,l-1)){std::cout<<"UNSAT\n";return 20;}}

    bool sat=dfs(s);report(); std::cout<<(sat?"SAT":timeout?"UNKNOWN":"UNSAT")<<"\n";
    return sat?10:timeout?0:20;
  }
};
int main(int argc,char** argv) {
  if(argc!=3&&argc!=5)return 1;
  Search s(std::stoi(argv[2]));s.load(argv[1]);
  if(argc==5)s.resume_mode(argv[3],argv[4]);
  return s.run();
}
