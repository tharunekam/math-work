// Replay using counts and XOR of non-falsified literals, without clause watches.
#include <algorithm>
#include <chrono>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using List=std::vector<int>;
struct Replay {
  int n=0,medium=0,held=0,maxDepth=0;
  unsigned long long bits=0,branches=0,leaves=0;
  std::ifstream ranked,original;
  bool compareOriginal;
  std::vector<List> rows,occur;
  List count,xors,satisfied,pos,values,trail,units;
  int code(int l) const { return (std::abs(l)<<1)+(l<0); }
  int literal(int c) const { return (c&1)?-(c/2):c/2; }
  int val(int l) const { return (l>0?1:-1)*values[std::abs(l)]; }
  Replay(const char* cnf,const char* rank,const char* plain):ranked(rank,std::ios::binary),compareOriginal(plain!=nullptr) {
    if (compareOriginal) original.open(plain,std::ios::binary);
    if (!ranked || (compareOriginal && !original)) throw std::runtime_error("missing certificate");
    std::ifstream file(cnf); std::string line; int m=0;
    while (std::getline(file,line)) {
      if (line.empty() || line[0]=='c') continue;
      std::istringstream s(line);
      if (line[0]=='p') {
        std::string p,k; if (!(s>>p>>k>>n>>m) || p!="p" || k!="cnf" || n<=0 || n>=256) throw std::runtime_error("header");
        occur.resize(2*n+2); values.resize(n+1); continue;
      }
      int lit,x=0,id=(int)rows.size(); List row;
      while (s>>lit && lit) {
        if (std::abs(lit)>n || std::find(row.begin(),row.end(),lit)!=row.end()) throw std::runtime_error("literal");
        row.push_back(lit); x^=code(lit); occur[code(lit)].push_back(id);
      }
      if (!s || lit || row.empty() || (s>>lit)) throw std::runtime_error("clause");
      if (row.size()==1) units.push_back(row[0]);
      else if (std::all_of(row.begin(),row.end(),[](int l){return l>0;})) pos.push_back(id);
      xors.push_back(x); count.push_back((int)row.size()); satisfied.push_back(0); rows.push_back(std::move(row));
    }
    if (m!=(int)rows.size() || !file.eof()) throw std::runtime_error("CNF count or IO");
  }
  bool propagate(List& queue) {
    while (!queue.empty()) {
      int l=queue.back(); queue.pop_back();
      if (val(l)) { if (val(l)<0) return false; continue; }
      values[std::abs(l)]=(l>0?1:-1); trail.push_back(l);
      for (int id:occur[code(l)]) ++satisfied[id];
      bool ok=true; int failed=code(-l);
      for (int id:occur[failed]) {
        xors[id]^=failed;
        int remaining=--count[id];
        if (!remaining) ok=false;
        else if (remaining==1 && !satisfied[id]) queue.push_back(literal(xors[id]));
      }
      if (!ok) return false;
    }
    return true;
  }
  void rewind(size_t h) {
    while (trail.size()>h) {
      int l=trail.back(); trail.pop_back(); values[std::abs(l)]=0;
      for (int id:occur[code(l)]) --satisfied[id];
      int restored=code(-l);
      for (int id:occur[restored]) { ++count[id]; xors[id]^=restored; }
    }
  }
  int bit() {
    if (!held) { medium=ranked.get(); if (medium<0) throw std::runtime_error("rank stream exhausted"); held=8; }
    ++bits; return (medium>>--held)&1;
  }
  int readSplit() {
    int best=n+1,which=-1;
    for (int id:pos) if (!satisfied[id] && count[id]<best) {
      best=count[id]; which=id; if (best==2) break;
    }
    if (which<0 || best<2) throw std::runtime_error("unavailable branch row");
    int width=0; while ((1<<width)<best) ++width;
    int cutoff=(1<<width)-best, rank=0;
    for (int j=1;j<width;++j) rank=2*rank+bit();
    if (rank>=cutoff) rank=2*rank+bit()-cutoff;
    List candidates; for (int l:rows[which]) if (!val(l)) candidates.push_back(l);
    std::sort(candidates.begin(),candidates.end());
    if ((int)candidates.size()!=best || rank<0 || rank>=best) throw std::runtime_error("invalid branch rank");
    int split=candidates[rank]; if (compareOriginal && original.get()!=split) throw std::runtime_error("original/compact split disagreement");
    return split;
  }
  void walk(int depth,List queue) {
    maxDepth=std::max(maxDepth,depth); if (depth>n) throw std::runtime_error("bad tree depth");
    if (!propagate(queue)) { ++leaves; return; }
    int l=readSplit(); ++branches; size_t h=trail.size();
    walk(depth+1,{l}); rewind(h); walk(depth+1,{-l}); rewind(h);
  }
  void run() {
    auto start=std::chrono::steady_clock::now(); walk(0,units);
    if ((medium&((1<<held)-1)) || ranked.peek()!=-1 || !ranked.eof() || (compareOriginal && (original.peek()!=-1 || !original.eof())) || leaves!=branches+1) throw std::runtime_error("padding, trailing hints or incomplete tree");
    std::cout<<"{\"unsat\":true,\"checked_input_clauses\":"<<rows.size()<<",\"variables\":"<<n<<",\"closed_unit_conflict_leaves\":"<<leaves<<",\"checked_splits\":"<<branches<<",\"peak_depth\":"<<maxDepth<<",\"decoded_rank_bits\":"<<bits<<",\"unused_nonpadding_bits\":0,\"seconds\":"<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"}\n";
  }
};
int main(int argc,char**argv) { if (argc!=3 && argc!=4) return 2; Replay(argv[1],argv[2],argc==4?argv[3]:nullptr).run(); }
