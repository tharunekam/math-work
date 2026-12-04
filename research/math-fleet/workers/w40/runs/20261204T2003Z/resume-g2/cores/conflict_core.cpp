// Keep the exact canonical clauses that occur in one implication-graph proof
// of each conflict leaf. The output is a zero-based list of input clause IDs.
#include "replay.hpp"

struct Trace : Replay {
  vector<pair<int,int>> todo;  // signed literal and its deriving clause, -1 for decisions
  vector<int> reason, seen;
  vector<unsigned> used;
  int epoch=0;

  void trace(int id) {
    if (id < 0 || seen[id] == epoch) return;
    seen[id] = epoch;
    ++used[id];
    for (int lit : clauses[id]) {
      if (values[abs(lit)] < 0) throw runtime_error("unassigned premise in conflict trace");
      trace(reason[abs(lit)]);
    }
  }

  int propagate_with_reasons() {
    while (!todo.empty()) {
      auto [lit,origin]=todo.back();
      todo.pop_back();
      int var=abs(lit), val=lit>0;
      if (values[var]>=0) {
        if (values[var]!=val) {
          if (origin<0) throw runtime_error("decision contradicts fixed variable");
          return origin;
        }
        continue;
      }
      values[var]=val;
      reason[var]=origin;
      trail.push_back(lit);
      ++assignments;
      int contradiction=-1;
      for (auto [id,sign]:occurrences[var]) {
        --unset[id];
        satisfied[id]+=(val==sign);
        if (!satisfied[id] && !unset[id] && contradiction<0) contradiction=id;
        else if (!satisfied[id] && unset[id]==1)
          for (int other:clauses[id]) if (values[abs(other)]<0) {
            todo.emplace_back(other,id);
            break;
          }
      }
      if (contradiction>=0) return contradiction;
    }
    return -1;
  }

  void walk() {
    if (cursor==tree.size()) throw runtime_error("premature tree end");
    int node=tree[cursor++], conflict=propagate_with_reasons();
    if (conflict>=0) {
      if (node) throw runtime_error("tree continued below propagated conflict");
      todo.clear();
      ++epoch;
      ++leaves;
      trace(conflict);
      return;
    }
    if (!node || abs(node)>=(int)values.size() || values[abs(node)]>=0)
      throw runtime_error("unjustified leaf or invalid split");
    const size_t saved=trail.size();
    ++branches;
    todo.emplace_back(node,-1); walk(); undo(saved);
    todo.emplace_back(-node,-1); walk(); undo(saved);
  }

  void extract() {
    if (initial_conflict) throw runtime_error("input has an empty clause");
    pending.clear();
    reason.assign(values.size(),-1);
    seen.assign(clauses.size(),0);
    used.assign(clauses.size(),0);
    for (size_t i=0;i<clauses.size();++i)
      if (clauses[i].size()==1) todo.emplace_back(clauses[i][0],int(i));
    walk();
    if (cursor!=tree.size()) throw runtime_error("tree suffix");
  }
};

int main(int argc,char **argv) {
  if (argc!=4) return 2;
  try {
    Trace t;
    t.read(argv[1],argv[2]);
    t.extract();
    ofstream out(argv[3]);
    if (!out) throw runtime_error("cannot write selected clause IDs");
    size_t count=0;
    for (size_t i=0;i<t.used.size();++i) if (t.used[i]) { out << i << ' ' << t.used[i] << '\n'; ++count; }
    cout << "{\"input_clauses\":" << t.clauses.size() << ",\"used_clauses\":" << count
         << ",\"branches\":" << t.branches << ",\"leaves\":" << t.leaves << "}\n";
    return 0;
  } catch(const exception &e) {cerr<<e.what()<<'\n';return 1;}
}
