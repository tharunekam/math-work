"""Instrument the 2.6.6 search to retain its exact unresolved DFS frontier."""
from pathlib import Path
root=Path(__file__).resolve().parent
s=(root/'tawSolver.cpp').read_text()
a='DLL_return_t dll(const Lit x) {'
b='''struct Frame {
  Lit x;
  bool second;
  Count_statistics entry;
  Frame(const Lit l, const bool b) : x(l), second(b), entry(n_nodes) {}
};
std::vector<Frame> dfs_path;
std::ofstream sample_cubes("sample-cubes.txt");
unsigned samples_logged=0;
void report_frontier() {
  std::cerr << "current_path";
  for (const Frame& f : dfs_path) std::cerr << " " << f.x << ":" << f.second;
  std::cerr << std::endl;
}
DLL_return_t dll(const Lit x, const bool second = false) {
  dfs_path.emplace_back(x,second);'''
assert s.count(a)==1
s=s.replace(a,b)
s=s.replace('dll(-y)','dll(-y,true)').replace('dll(-x)','dll(-x,true)')
a='  changes.reactivate_0();\n  return result;'
b='''  changes.reactivate_0();
  const auto size = n_nodes - dfs_path.back().entry;
  if (!result && size >= 15 && size <= 180 && samples_logged < 16) {
    sample_cubes << size;
    for (const Frame& f : dfs_path) sample_cubes << " " << f.x;
    sample_cubes << std::endl;
    ++samples_logged;
  }
  dfs_path.pop_back();
  return result;'''
assert s.count(a)==1
s=s.replace(a,b)
s=s.replace('  output(unknown);','  report_frontier();\n  output(unknown);')
(root/'tawFrontier.cpp').write_text(s)
