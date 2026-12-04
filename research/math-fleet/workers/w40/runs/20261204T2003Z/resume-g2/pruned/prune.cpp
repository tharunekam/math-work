// The generator uses the archived watched-literal solver for propagation. Its
// output is independently validated by the occurrence-counting verifier.
#include "watched_solver.hpp"

struct Pruner {
  Solver solver;
  vector<int> src, result;
  vector<size_t> end;
  size_t forced = 0, early_conflicts = 0;

  void read_tree(const char *name) {
    ifstream input(name);
    int x;
    while (input >> x) src.push_back(x);
    if (!input.eof() || src.empty()) throw runtime_error("invalid input tree");
    end.resize(src.size());
    for (size_t i = src.size(); i-- > 0;) {
      if (!src[i]) { end[i] = i+1; continue; }
      if (abs(src[i]) > solver.n || i+1 >= src.size() || end[i+1] >= src.size())
        throw runtime_error("invalid branch, child or variable");
      end[i] = end[end[i+1]];
    }
    if (end[0] != src.size()) throw runtime_error("trailing tree");
  }

  void visit(size_t i, bool viable) {
    if (!viable || !solver.propagate()) {
      result.push_back(0);
      early_conflicts += src[i] != 0;
      return;
    }
    int lit = src[i];
    if (!lit) throw runtime_error("leaf survived canonical unit propagation");
    size_t left = i+1, right = end[left];
    if (solver.eval(lit) >= 0) {
      ++forced;
      visit(solver.eval(lit) ? left : right, true);
      return;
    }
    result.push_back(lit);
    const size_t saved = solver.trail.size();
    visit(left, solver.enqueue(lit));
    solver.backtrack(saved);
    visit(right, solver.enqueue(-lit));
    solver.backtrack(saved);
  }
};

int main(int argc, char **argv) {
  if (argc != 4) return 2;
  try {
    Pruner pruner;
    bool initial = pruner.solver.read(argv[1]);
    pruner.read_tree(argv[2]);
    pruner.visit(0, initial);
    ofstream output(argv[3]);
    if (!output) throw runtime_error("cannot open output");
    for (int n : pruner.result) output << n << ' ';
    output << '\n';
    cout << "{\"input_decisions\":" << pruner.src.size()/2
         << ",\"output_decisions\":" << pruner.result.size()/2
         << ",\"forced_visited_splits\":" << pruner.forced
         << ",\"early_conflicts\":" << pruner.early_conflicts << "}\n";
  } catch (const exception &e) { cerr << e.what() << '\n'; return 1; }
}
