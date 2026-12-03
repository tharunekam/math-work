// Monotone hitting search with input-clause explanations and exact backjumping.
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
using Word=std::uint64_t;
constexpr int N=278,VW=5,EW=40;
template<int W> struct Bits{
  std::array<Word,W> a{};
  void put(int i){a[i/64]|=Word(1)<<(i%64);}
  void del(int i){a[i/64]&=~(Word(1)<<(i%64));}
  bool has(int i)const{return a[i/64]&(Word(1)<<(i%64));}
  void add(const Bits& b){for(int i=0;i<W;++i)a[i]|=b.a[i];}
  template<class F> void each(F f)const{for(int i=0;i<W;++i)for(Word z=a[i];z;z&=z-1)f(64*i+std::countr_zero(z));}
};
using Cells=Bits<VW>;using Edges=Bits<EW>;
struct State{Cells free,red; Edges needed;std::array<int,N> why{};};
struct Effect{int v,reason;};
struct Option{int v,cover;};
struct Result{Cells deps;int proof_id=0;};
class Solver{
  int n=0,limit,proofcap=0;
  std::vector<std::vector<int>> clauses;
  std::vector<Cells> positive;
  std::vector<int> posid;
  std::array<Edges,N> contains{};
  std::array<std::vector<Effect>,N> bad1{};
  std::array<std::array<std::vector<Effect>,N>,N> bad2{};
  std::vector<Effect> initial_blue;
  std::vector<int> assumptions;
  std::chrono::steady_clock::time_point t0;
  unsigned long long nodes=0,branches=0,jumps=0,conflicts=0,units=0,next_report=2000000;
  bool sat=false,unknown=false;
  std::ofstream proof;
  int nextid=0;
  std::vector<int> fixedids;
  double time()const{return std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();}
  bool tracing()const{return proofcap>0;}
  int emit(const State& s, const Cells& deps,const std::vector<int>& hints){
    if(!tracing())return 0;
    const int id=++nextid;proof<<id<<" ";
    deps.each([&](int v){proof<<(s.red.has(v)?-(v+1):v+1)<<" ";});
    proof<<"0 ";for(int h:hints)proof<<h<<" ";proof<<"0\n";
    if(proof.tellp()>proofcap)throw std::length_error("proof cap exceeded");
    return id;
  }
  Result explain(const State& s,int failed){
    ++conflicts;Cells seen,dependencies;std::vector<int> hints;
    auto visit=[&](auto&& self,int v)->void{
      if(seen.has(v))return;
      seen.put(v);
      const int h=s.why[v];
      if(h==-1){dependencies.put(v);return;}
      if(h==0)throw std::logic_error("missing assignment reason");
      if(h<=-2){if(tracing())hints.push_back(fixedids.at(-2-h));return;}
      for(int l:clauses[h-1])if(std::abs(l)-1!=v)self(self,std::abs(l)-1);
      if(tracing())hints.push_back(h);
    };
    for(int l:clauses[failed-1])visit(visit,std::abs(l)-1);
    if(tracing())hints.push_back(failed);
    return {dependencies,emit(s,dependencies,hints)};
  }
  int block(State& s,int v,int reason){
    if(s.red.has(v))return reason;
    if(s.free.has(v)){s.free.del(v);s.why[v]=reason;}
    return 0;
  }
  int place(State& s,int v,int reason){
    if(!s.free.has(v))throw std::logic_error("red unavailable");
    s.why[v]=reason;s.free.del(v);
    for(int w=0;w<EW;++w)s.needed.a[w]&=~contains[v].a[w];
    int fail=0;
    for(auto [c,h]:bad1[v])if(!fail)fail=block(s,c,h);
    s.red.each([&](int u){for(auto [c,h]:bad2[v][u])if(!fail)fail=block(s,c,h);});
    s.red.put(v);
    return fail;
  }
  int select(const State& s,int& count)const {
    int best=-1;count=N+1;
    for(int w=0;w<EW;++w)for(Word es=s.needed.a[w];es;es&=es-1){
      int e=64*w+std::countr_zero(es),k=0;
      for(int j=0;j<VW;++j)k+=std::popcount(positive[e].a[j]&s.free.a[j]);
      if(k<count){best=e;count=k;if(!k)return e;}
    }
    return best;
  }
  Result dfs(State s){
    ++nodes;
    if((nodes%1024)==0&&time()>limit){unknown=true;return {};}
    if(nodes>=next_report){report();next_report+=2000000;}
    int edge,count;
    for(;;){
      edge=select(s,count);
      if(edge<0){
        for(auto&c:clauses)if(!std::any_of(c.begin(),c.end(),[&](int l){return s.red.has(std::abs(l)-1)==(l>0);}))throw std::logic_error("invalid model");
        sat=true;std::cout<<"model red";s.red.each([](int v){std::cout<<" "<<v+1;});std::cout<<"\n";return {};
      }
      if(count==0)return explain(s,posid[edge]);
      if(count>1)break;
      int cand=-1;positive[edge].each([&](int v){if(s.free.has(v))cand=v;});
      ++units;int bad=place(s,cand,posid[edge]);
      if(bad)return explain(s,bad);
    }
    std::vector<Option> opts;
    positive[edge].each([&](int v){if(!s.free.has(v))return;int k=0;for(int w=0;w<EW;++w)k+=std::popcount(s.needed.a[w]&contains[v].a[w]);opts.push_back({v,k});});
    std::sort(opts.begin(),opts.end(),[](auto l,auto r){return l.cover!=r.cover?l.cover>r.cover:l.v<r.v;});
    return branch(s,edge,opts,0);
  }
  Result branch(State s,int edge,const std::vector<Option>& opts,int j){
    const int v=opts[j].v;
    if(j+1==int(opts.size())){
      ++units;
      int bad=place(s,v,posid[edge]);
      return bad?explain(s,bad):dfs(s);
    }
    ++branches;
    State r=s;int bad=place(r,v,-1);
    Result a=bad?explain(r,bad):dfs(r);
    if(sat||unknown)return {};
    if(!a.deps.has(v)){++jumps;return a;}
    block(s,v,-1);
    Result b=branch(s,edge,opts,j+1);
    if(sat||unknown)return {};
    if(!b.deps.has(v)){++jumps;return b;}
    a.deps.add(b.deps);a.deps.del(v);
    return {a.deps,emit(s,a.deps,{a.proof_id,b.proof_id})};
  }
public:
  explicit Solver(int seconds):limit(seconds){}
  void load(std::string file){
    std::ifstream f(file);std::string l;
    while(std::getline(f,l)){
      if(l.empty()||l[0]=='c')continue;std::istringstream is(l);
      if(l[0]=='p'){std::string p,cnf;int m;is>>p>>cnf>>n>>m;if(n>N)throw std::runtime_error("too many cells");continue;}
      int v;std::vector<int> c;while(is>>v&&v)c.push_back(v);
      clauses.push_back(c);int id=clauses.size();
      if(*std::min_element(c.begin(),c.end())>0){
        Cells bits;int i=positive.size();for(int x:c){bits.put(x-1);contains[x-1].put(i);}positive.push_back(bits);posid.push_back(id);
      }else{
        if(*std::max_element(c.begin(),c.end())>=0||c.size()>3)throw std::runtime_error("signed input");
        for(int&x:c)x=-x-1;
        if(c.size()==1)initial_blue.push_back({c[0],id});
        else if(c.size()==2){bad1[c[0]].push_back({c[1],id});bad1[c[1]].push_back({c[0],id});}
        else for(int i=0;i<3;++i)for(int j=0;j<3;++j)if(i!=j)bad2[c[i]][c[j]].push_back({c[3-i-j],id});
      }
    }
  }
  void cube(const char* file){std::ifstream f(file);int l;while(f>>l)assumptions.push_back(l);}
  void trace(const char* file,int maxbytes){proofcap=maxbytes;proof.open(file);}
  void report(){std::cout<<"seconds "<<time()<<" nodes "<<nodes<<" binary "<<branches<<" jumps "<<jumps<<" units "<<units<<" conflicts "<<conflicts<<"\n"<<std::flush;}
  int run(){
    State s;for(int i=0;i<n;++i)s.free.put(i);for(int i=0;i<int(positive.size());++i)s.needed.put(i);
    for(auto [v,h]:initial_blue)block(s,v,h);
    int h=clauses.size();for(int l:assumptions)fixedids.push_back(++h);nextid=h;
    for(int k=0;k<int(assumptions.size());++k){int l=assumptions[k];
      if(l<0)block(s,-l-1,-2-k);
      else if(!s.free.has(l-1)||place(s,l-1,-2-k))throw std::logic_error("initially contradictory fixed cube");
    }
    t0=std::chrono::steady_clock::now();
    Result result=dfs(s);report();
    if(!unknown&&!sat&&std::any_of(result.deps.a.begin(),result.deps.a.end(),[](Word w){return w!=0;}))throw std::logic_error("leftover root decisions");
    std::cout<<(unknown?"UNKNOWN":sat?"SAT":"UNSAT")<<"\n";return unknown?0:sat?10:20;
  }
};
int main(int argc,char**argv){if(argc!=3&&argc!=4&&argc!=6)return 1;Solver s(std::stoi(argv[2]));s.load(argv[1]);
  if(argc>=4)s.cube(argv[3]);if(argc==6)s.trace(argv[4],std::stoi(argv[5]));return s.run();}
