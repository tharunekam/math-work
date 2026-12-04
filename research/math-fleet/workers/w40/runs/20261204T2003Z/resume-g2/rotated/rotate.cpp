// Restricted alternative branching at disjoint bottom subtrees. Every trial
// uses the full canonical clauses to unit-propagate and retains the original
// subtree as its refutation for each new branch.
#include "pruner.hpp"

struct Optimizer {
  Pruner pr;
  vector<int> output;
  int limit, candidateLimit;
  size_t improved = 0, tested = 0;

  void improve(size_t i, bool viable) {
    if (!viable || !pr.solver.propagate()) {
      output.push_back(0);
      return;
    }
    const int x = pr.src[i];
    if (!x || pr.solver.eval(x) >= 0) throw runtime_error("expected an undecided variable in pruned tree");
    const size_t left = i + 1, right = pr.end[left];
    const size_t size = pr.end[i] - i, saved = pr.solver.trail.size();
    if (size / 2 > size_t(limit)) {
      output.push_back(x);
      improve(left, pr.solver.enqueue(x));
      pr.solver.backtrack(saved);
      improve(right, pr.solver.enqueue(-x));
      pr.solver.backtrack(saved);
      return;
    }

    vector<int> best(pr.src.begin()+i, pr.src.begin()+pr.end[i]);
    if (size >= 5) {
      vector<int> counts(pr.solver.n+1), choices;
      for (size_t j=left; j<pr.end[i]; ++j) {
        int y = abs(pr.src[j]);
        if (y && y != abs(x) && pr.solver.eval(y) < 0 && !counts[y]++) choices.push_back(y);
      }
      stable_sort(choices.begin(), choices.end(), [&](int a, int b){ return counts[a]>counts[b]; });
      if (choices.size() > size_t(candidateLimit)) choices.resize(candidateLimit);
      for (int y : choices) {
        ++tested;
        pr.result.clear();
        pr.result.push_back(y);
        pr.visit(i, pr.solver.enqueue(y));
        pr.solver.backtrack(saved);
        if (pr.result.size()+1 >= best.size()) continue;
        pr.visit(i, pr.solver.enqueue(-y));
        pr.solver.backtrack(saved);
        if (pr.result.size() < best.size()) best = pr.result;
      }
    }
    if (best.size() < size) ++improved;
    output.insert(output.end(),best.begin(),best.end());
  }
};

int main(int argc, char **argv) {
  if (argc != 6) return 2;
  try {
    Optimizer op;
    op.limit = stoi(argv[4]);
    op.candidateLimit = stoi(argv[5]);
    if (op.limit < 1 || op.candidateLimit < 1) throw runtime_error("invalid search limits");
    bool viable = op.pr.solver.read(argv[1]);
    op.pr.read_tree(argv[2]);
    op.improve(0,viable);
    ofstream out(argv[3]);
    if (!out) throw runtime_error("cannot open output");
    for (int n : op.output) out << n << ' ';
    out << '\n';
    cout << "{\"input_decisions\":" << op.pr.src.size()/2
         << ",\"output_decisions\":" << op.output.size()/2
         << ",\"improved_subtrees\":" << op.improved
         << ",\"alternatives_tested\":" << op.tested << "}\n";
    return 0;
  } catch (const exception &e) { cerr << e.what() << '\n'; return 1; }
}
