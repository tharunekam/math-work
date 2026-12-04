// Deterministic watched-literal DPLL probe. No clause learning and no solver trust.
// A completed UNSAT tree is independently replayable by unit propagation.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

struct Solver {
  vector<vector<int>> clauses, watch;
  vector<int> wa, wb, trail, values, tree;
  int n = 0, qhead = 0;
  long long decisions = 0, conflicts = 0, propagations = 0, limit = 200000;
  double seconds = 35;
  chrono::steady_clock::time_point start = chrono::steady_clock::now();
  int index(int lit) { return 2 * abs(lit) + (lit < 0); }
  int eval(int lit) {
    int v = values[abs(lit)];
    return v < 0 ? -1 : (v == (lit > 0));
  }
  bool enqueue(int lit) {
    int v = eval(lit);
    if (v >= 0) return v == 1;
    values[abs(lit)] = lit > 0;
    trail.push_back(lit);
    return true;
  }
  bool propagate() {
    while (qhead < (int)trail.size()) {
      int falsified = -trail[qhead++];
      ++propagations;
      auto &ws = watch[index(falsified)];
      size_t k = 0;
      while (k < ws.size()) {
        int id = ws[k];
        auto &c = clauses[id];
        int &bad = c[wa[id]] == falsified ? wa[id] : wb[id];
        int otherpos = c[wa[id]] == falsified ? wb[id] : wa[id];
        int other = c[otherpos];
        if (eval(other) == 1) { ++k; continue; }
        int replacement = -1;
        for (int j = 0; j < (int)c.size(); ++j)
          if (j != otherpos && j != bad && eval(c[j]) != 0) { replacement = j; break; }
        if (replacement >= 0) {
          bad = replacement;
          watch[index(c[replacement])].push_back(id);
          ws[k] = ws.back(); ws.pop_back();
        } else {
          if (!enqueue(other)) return false;
          ++k;
        }
      }
    }
    return true;
  }
  void backtrack(int size) {
    while ((int)trail.size() > size) {
      values[abs(trail.back())] = -1;
      trail.pop_back();
    }
    qhead = size;
  }
  int choose() {
    vector<long long> pos(n + 1), neg(n + 1);
    bool unfinished = false;
    for (auto &c : clauses) {
      bool sat = false;
      int count = 0;
      for (int lit : c) {
        int v = eval(lit);
        if (v == 1) { sat = true; break; }
        count += v < 0;
      }
      if (sat) continue;
      unfinished = true;
      if (count < 2) throw runtime_error("unit propagation missed a clause");
      int weight = 1 << (10 - min(count, 10));
      for (int lit : c) if (eval(lit) < 0)
        (lit > 0 ? pos[abs(lit)] : neg[abs(lit)]) += weight;
    }
    if (!unfinished) return 0;
    int best = 0;
    long long score = -1;
    for (int v = 1; v <= n; ++v) if (values[v] < 0) {
      long long s = pos[v] * neg[v] + pos[v] + neg[v];
      if (s > score) { score = s; best = v; }
    }
    return pos[best] >= neg[best] ? best : -best;
  }
  // 0 = UNSAT, 1 = SAT, 2 = resource cutoff.
  int solve() {
    if (!propagate()) { ++conflicts; tree.push_back(0); return 0; }
    int choice = choose();
    if (!choice) return 1;
    if (++decisions > limit || chrono::duration<double>(chrono::steady_clock::now()-start).count() > seconds)
      return 2;
    tree.push_back(choice);
    int saved = trail.size();
    enqueue(choice);
    int left = solve();
    if (left != 0) return left;
    backtrack(saved);
    enqueue(-choice);
    int right = solve();
    if (right != 0) return right;
    backtrack(saved);
    return 0;
  }
  bool read(const string &path) {
    ifstream f(path);
    string line;
    vector<int> c;
    while (getline(f, line)) {
      if (line.empty() || line[0] == 'c') continue;
      if (line[0] == 'p') {
        istringstream s(line); string p, cnf; int count;
        s >> p >> cnf >> n >> count;
        continue;
      }
      istringstream s(line); int lit;
      while (s >> lit) {
        if (lit) c.push_back(lit);
        else { clauses.push_back(c); c.clear(); }
      }
    }
    if (!c.empty() || !n) throw runtime_error("invalid input");
    values.assign(n + 1, -1); watch.resize(2 * n + 2);
    wa.resize(clauses.size()); wb.resize(clauses.size());
    for (int i = 0; i < (int)clauses.size(); ++i) {
      auto &c = clauses[i];
      if (c.empty()) return false;
      if (c.size() == 1) { if (!enqueue(c[0])) return false; continue; }
      wa[i] = 0; wb[i] = 1;
      watch[index(c[0])].push_back(i); watch[index(c[1])].push_back(i);
    }
    return true;
  }
};

int main(int argc, char **argv) {
  if (argc < 3) return 2;
  Solver s;
  if (argc > 3) s.seconds = stod(argv[3]);
  if (argc > 4) s.limit = stoll(argv[4]);
  int result;
  try { result = s.read(argv[1]) ? s.solve() : 0; }
  catch (const exception &e) { cerr << e.what() << '\n'; return 3; }
  double elapsed = chrono::duration<double>(chrono::steady_clock::now()-s.start).count();
  if (!result) { ofstream f(argv[2]); for (int v : s.tree) f << v << ' '; f << '\n'; }
  cout << "{\"result\":\"" << (result == 0 ? "UNSAT_UNVERIFIED" : result == 1 ? "SAT_UNVERIFIED" : "CUTOFF")
       << "\",\"decisions\":" << s.decisions << ",\"conflicts\":" << s.conflicts
       << ",\"propagations\":" << s.propagations << ",\"elapsed_seconds\":" << elapsed
       << ",\"tree_entries\":" << s.tree.size() << "}\n";
}
