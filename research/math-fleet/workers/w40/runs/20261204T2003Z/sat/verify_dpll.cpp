// Independent DPLL replay using occurrence counts, not watched literals.
// Every certificate node is checked; no SAT solver library or generation code.
#include <chrono>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
struct Replay {
  vector<vector<int>> clauses;
  vector<vector<pair<int,bool>>> occurrences;
  vector<int> values, unset, satisfied, trail, pending, tree;
  size_t cursor = 0;
  long long branches = 0, leaves = 0, assignments = 0;
  bool initial_conflict = false;
  void read(const string &cnf, const string &cert) {
    ifstream f(cnf); string line; vector<int> c; int n = 0;
    while (getline(f,line)) {
      if (line.empty() || line[0]=='c') continue;
      if (line[0]=='p') { istringstream ss(line); string p,k; int count;ss>>p>>k>>n>>count;continue; }
      istringstream ss(line);int lit;
      while(ss>>lit) { if(lit)c.push_back(lit);else {clauses.push_back(c);c.clear();} }
    }
    if (!c.empty() || !n) throw runtime_error("bad CNF");
    values.assign(n+1,-1);occurrences.resize(n+1);unset.resize(clauses.size());satisfied.resize(clauses.size());
    for(int i=0;i<(int)clauses.size();++i) {
      unset[i]=clauses[i].size();
      for(int lit:clauses[i]) occurrences[abs(lit)].emplace_back(i,lit>0);
      if(clauses[i].empty()) initial_conflict=true;
      if(clauses[i].size()==1) pending.push_back(clauses[i][0]);
    }
    ifstream g(cert);int lit;while(g>>lit) tree.push_back(lit);
  }
  bool propagate() {
    while(!pending.empty()) {
      int lit=pending.back();pending.pop_back();int var=abs(lit),val=lit>0;
      if(values[var]>=0) {if(values[var]!=val){pending.clear();return false;}continue;}
      values[var]=val;trail.push_back(lit);++assignments;
      bool conflict=false;
      for(auto [id,sign]:occurrences[var]) {
        --unset[id];satisfied[id]+=(val==sign);
        if(!satisfied[id] && !unset[id]) conflict=true;
        else if(!satisfied[id] && unset[id]==1)
          for(int other:clauses[id]) if(values[abs(other)]<0) {pending.push_back(other);break;}
      }
      // Finish all occurrences before undoing this assignment.
      if(conflict) {pending.clear();return false;}
    }
    return true;
  }
  void undo(size_t size) {
    pending.clear();
    while(trail.size()>size) {
      int lit=trail.back();trail.pop_back();int var=abs(lit),val=lit>0;
      for(auto [id,sign]:occurrences[var]) {++unset[id];satisfied[id]-=(val==sign);}
      values[var]=-1;
    }
  }
  void verify() {
    bool consistent=!initial_conflict && propagate();
    if(cursor==tree.size()) throw runtime_error("tree ended before conclusion");
    int node=tree[cursor++];
    if(!consistent) {
      if(node!=0) throw runtime_error("nonleaf at propagated conflict");
      ++leaves;return;
    }
    if(!node) throw runtime_error("unjustified conflict leaf");
    if(abs(node)>=(int)values.size() || values[abs(node)]>=0)
      throw runtime_error("decision on out-of-range or assigned variable");
    ++branches;size_t saved=trail.size();
    pending.push_back(node);verify();undo(saved);
    pending.push_back(-node);verify();undo(saved);
  }
};
int main(int argc,char **argv) {
  if(argc!=3)return 2;
  auto start=chrono::steady_clock::now();Replay p;
  try {
    p.read(argv[1],argv[2]);p.verify();
    if(p.cursor!=p.tree.size())throw runtime_error("unconsumed trailing tree nodes");
    cout<<"{\"independent_replay\":\"PASS\",\"branches\":"<<p.branches
        <<",\"conflict_leaves\":"<<p.leaves<<",\"assignments\":"<<p.assignments
        <<",\"elapsed_seconds\":"<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"}\n";
  } catch(const exception &e) {cerr<<e.what()<<'\n';return 1;}
}
