// Forward RUP proof checker. Every surviving clause is input or already checked.
// An optional LRAT file records the actual unit-propagation reasons for each step.
#include <algorithm>
#include <charconv>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using Row = std::vector<int>;
struct RowHash {
  size_t operator()(const Row& c) const {
    size_t h = 1469598103934665603ULL;
    for (int l : c) h = (h ^ (size_t)l) * 1099511628211ULL;
    return h;
  }
};
struct Clause { Row literals; bool active = true; };
struct Watch { int id, other; };
class DB {
  int n, inputCount;
  std::vector<Clause> clauses{1};
  std::vector<std::vector<Watch>> watches;
  Row values, trail, reasons;
  size_t next = 0;
  int rootConflict = 0;
  std::unordered_map<Row,Row,RowHash> live;
  static int index(int lit) { return 2*std::abs(lit)+(lit<0); }
  int value(int lit) const { return lit > 0 ? values[lit] : -values[-lit]; }
  void assign(int lit, int reason) {
    values[std::abs(lit)] = lit > 0 ? 1 : -1;
    reasons[std::abs(lit)] = reason;
    trail.push_back(lit);
  }
  int propagate() {
    while (next < trail.size()) {
      int falsified = -trail[next++];
      auto& ws = watches[index(falsified)];
      for (size_t i = 0; i < ws.size();) {
        Watch& w = ws[i];
        if (!clauses[w.id].active) { ws[i] = ws.back(); ws.pop_back(); continue; }
        if (value(w.other) > 0) { ++i; continue; }
        auto& c = clauses[w.id].literals;
        if (c[1] == falsified) std::swap(c[0],c[1]);
        if (c[0] != falsified) throw std::runtime_error("watch invariant");
        w.other = c[1];
        if (value(c[1]) > 0) { ++i; continue; }
        size_t k = 2;
        while (k < c.size() && value(c[k]) < 0) ++k;
        if (k < c.size()) {
          std::swap(c[0],c[k]);
          watches[index(c[0])].push_back({w.id,c[1]});
          ws[i] = ws.back(); ws.pop_back(); continue;
        }
        if (value(c[1]) < 0) return w.id;
        assign(c[1],w.id); ++i;
      }
    }
    return 0;
  }
  // Keep just the propagation steps on which this conflict depends. Under the
  // actual target clause's negation some of those steps may already be assigned.
  Row hints(const Row& target, int conflict) const {
    Row needed(n+1), history;
    auto mark = [&](int id, int except) {
      for (int lit : clauses[id].literals) if (lit != except) needed[std::abs(lit)] = 1;
    };
    mark(conflict,0);
    for (auto it=trail.rbegin(); it!=trail.rend(); ++it) {
      int v=std::abs(*it), id=reasons[v];
      if (!needed[v] || !id || id==conflict) continue;
      history.push_back(id); mark(id,*it);
    }
    std::reverse(history.begin(),history.end()); history.push_back(conflict);
    Row assignment(n+1), result;
    for (int lit : target) assignment[std::abs(lit)] = lit > 0 ? -1:1;
    for (int id : history) {
      bool satisfied=false; int free=0,last=0;
      for (int lit : clauses[id].literals) {
        int val = assignment[std::abs(lit)] * (lit>0?1:-1);
        if (val>0) { satisfied=true; break; }
        if (val==0) { ++free; last=lit; }
      }
      if (satisfied) continue;
      if (free>1) throw std::runtime_error("non-unit LRAT hint");
      result.push_back(id);
      if (!free) return result;
      assignment[std::abs(last)] = last>0?1:-1;
    }
    throw std::runtime_error("missing LRAT conflict");
  }
public:
  DB(int n, int m) : n(n),inputCount(m),watches(2*n+2),values(n+1),reasons(n+1) {}
  int size() const { return (int)clauses.size()-1; }
  void add(const Row& ordered) {
    int id = (int)clauses.size(); clauses.push_back({ordered,true});
    auto& c=clauses.back().literals;
    live[ordered].push_back(id);
    if (rootConflict) return;
    for (int lit : c) if (value(lit)>0) return;
    auto mid=std::partition(c.begin(),c.end(),[&](int lit){return value(lit)==0;});
    size_t count=(size_t)(mid-c.begin());
    if (!count) rootConflict=id;
    else if (count==1) { assign(c[0],id);rootConflict=propagate(); }
    else {
      watches[index(c[0])].push_back({id,c[1]});
      watches[index(c[1])].push_back({id,c[0]});
    }
  }
  void remove(const Row& c) {
    auto it=live.find(c); if (it==live.end()) return;
    // Keep the exact input. A deletion is a memory hint; each RUP step
    // proved from the input plus earlier checked clauses is sound.
    if (it->second.back()<=inputCount) return;
    clauses[it->second.back()].active=false;
    it->second.pop_back(); if (it->second.empty()) live.erase(it);
  }
  bool completeWithLookahead(const Row& c, FILE* lrat, int& bridges) {
    // Each bridge (C or x) is itself verified directly by RUP before admission.
    // Only test variables not implied by C's negation under the existing clauses.
    for (int pass=0;pass<3;++pass) {
      size_t start=trail.size();
      for (int lit:c) if (!value(lit)) assign(-lit,0);
      if (propagate()) throw std::runtime_error("unexpected conflict in lookahead");
      Row undecided;
      for (int v=1;v<=n;++v) if (!values[v]) undecided.push_back(v);
      while (trail.size()>start) { int v=std::abs(trail.back()); values[v]=0; reasons[v]=0; trail.pop_back(); }
      next=start;
      int before=bridges;
      for (int v:undecided) {
        for (int lit:{v,-v}) {
          Row local=c; local.insert(std::lower_bound(local.begin(),local.end(),lit),lit);
          if (!check(local,nullptr)) continue;
          if (!check(local,lrat)) throw std::runtime_error("RUP bridge changed");
          add(local); ++bridges;
          if (check(c,lrat)) return true;
          break;
        }
      }
      if (before==bridges) break;
    }
    return false;
  }
  bool check(const Row& c, FILE* lrat) {
    size_t h=trail.size(); int conflict=rootConflict;
    for (int lit : c) {
      if (conflict) break;
      int cur=value(-lit);
      if (!cur) assign(-lit,0);
      else if (cur<0) {
        conflict=reasons[std::abs(lit)];
        if (!conflict) throw std::runtime_error("tautology in proof");
        break;
      }
    }
    if (!conflict) conflict=propagate();
    if (conflict && lrat) {
      auto reason=hints(c,conflict);
      std::fprintf(lrat,"%d ",size()+1);
      for (int lit:c) std::fprintf(lrat,"%d ",lit);
      std::fputs("0 ",lrat);
      for (int id:reason) std::fprintf(lrat,"%d ",id);
      std::fputs("0\n",lrat);
      if (std::ferror(lrat)) throw std::runtime_error("LRAT write error");
    }
    while (trail.size()>h) { int v=std::abs(trail.back()); values[v]=0; reasons[v]=0; trail.pop_back(); }
    next=h;
    return conflict!=0;
  }
};
Row parse(const char* p, int n) {
  Row c; char* end;
  while (true) {
    while (*p==' ' || *p=='\t') ++p;
    long x=std::strtol(p,&end,10);
    if (end==p || x < -n || x > n) throw std::runtime_error("bad literal or missing zero");
    p=end;
    if (!x) break;
    c.push_back((int)x);
  }
  while (*p==' '||*p=='\t'||*p=='\r'||*p=='\n') ++p;
  if (*p) throw std::runtime_error("trailing tokens");
  std::sort(c.begin(),c.end()); c.erase(std::unique(c.begin(),c.end()),c.end());
  return c;
}
int main(int argc,char** argv) {
  if (argc<2 || argc>3) return 2;
  std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
  std::ifstream input(argv[1]); std::string line;
  while (std::getline(input,line) && (line.empty() || line[0]=='c')) {}
  int n=0,m=0; char junk;
  if (std::sscanf(line.c_str(),"p cnf %d %d %c",&n,&m,&junk)!=2 || n<1 || m<1) return 2;
  DB db(n,m); std::unordered_map<Row,bool,RowHash> inputs;
  while (std::getline(input,line)) {
    if (line.empty() || line[0]=='c') continue;
    auto c=parse(line.c_str(),n); inputs[c]=true; db.add(c);
  }
  if (!input.eof() || db.size()!=m) throw std::runtime_error("invalid CNF count or I/O");
  FILE* lrat=argc==3?std::fopen(argv[2],"w"):nullptr;
  if (argc==3 && !lrat) return 2;
  int lines=0,adds=0,dels=0,exact=0,extra=0,skipped=0,bridges=0; bool empty=false;
  while (std::getline(std::cin,line)) {
    ++lines;
    if (line.empty() || line[0]=='c') continue;
    if (empty) throw std::runtime_error("record after empty clause");
    char op=line[0]; const char* p=line.c_str()+(op=='i'||op=='d');
    auto c=parse(p,n);
    if (op=='d') { ++dels; db.remove(c); continue; }
    if (op=='i' && inputs.count(c)) { ++exact; continue; }
    if (op=='i') ++extra;
    if (!db.check(c,lrat) && !db.completeWithLookahead(c,lrat,bridges)) {
      if (c.empty() || op=='i') { std::cerr<<"Failed required clause at "<<lines<<"\n"; return 1; }
      if (++skipped<=10) std::cerr<<"Unused non-RUP candidate at "<<lines<<"\n";
      continue;
    }
    ++adds; empty=c.empty(); db.add(c);
    if (adds % 100000==0) std::cerr<<adds<<" checked\n";
  }
  if (!std::cin.eof() || (lrat && std::fclose(lrat)!=0)) return 2;
  std::cout<<"{\"unsat\":"<<(empty?"true":"false")<<",\"variables\":"<<n<<",\"input_clauses\":"<<m
    <<",\"lines\":"<<lines<<",\"checked_additions\":"<<adds<<",\"bridges\":"<<bridges<<",\"skipped_unused_candidates\":"<<skipped<<",\"deletions\":"<<dels
    <<",\"exact_input_markers\":"<<exact<<",\"nonoriginal_input_markers_proven\":"<<extra<<",\"last_record_empty\":"<<(empty?"true":"false")<<"}\n";
  return empty?0:1;
}
