// Independent positive-hint LRAT checker. No watched literals and no solver.
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Row = std::vector<int>;
int main(int argc, char **argv) {
  if (argc!=2) return 2;
  std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
  std::ifstream input(argv[1]); std::string line;
  std::vector<Row> formula(1); int n=0,m=0;
  while (std::getline(input,line)) {
    if (line.empty() || line[0]=='c') continue;
    if (line[0]=='p') {
      std::istringstream stream(line); std::string p,fmt;
      if (!(stream>>p>>fmt>>n>>m) || p!="p" || fmt!="cnf" || n<=0 || m<=0) return 2;
      continue;
    }
    Row c; int lit; std::istringstream stream(line);
    while (stream>>lit && lit) { if (std::abs(lit)>n) return 2; c.push_back(lit); }
    if (!stream || lit || (stream>>lit)) return 2;
    formula.push_back(std::move(c));
  }
  if ((int)formula.size()!=m+1 || !input.eof()) return 2;
  bool empty=false; unsigned long long hints=0,proofLiterals=0; int id;
  while (std::cin>>id) {
    if (empty || id!=(int)formula.size()) return 3;
    int l=0; Row assignment(n+1), c;
    while (std::cin>>l && l) {
      if (std::abs(l)>n) return 3;
      if (assignment[std::abs(l)]!=0) return 3;
      assignment[std::abs(l)]=(l>0?-1:1); c.push_back(l); ++proofLiterals;
    }
    if (!std::cin || l) return 3;
    int h; bool conflict=false;
    while (std::cin>>h && h) {
      if (h<=0 || h>=id || conflict) return 4;
      int open=0,freeLit=0;
      for (int lit : formula[h]) {
        int v=assignment[std::abs(lit)] * (lit>0?1:-1);
        if (v>0) return 4;
        if (!v) { if (++open>1) return 4; freeLit=lit; }
      }
      if (!open) conflict=true;
      else assignment[std::abs(freeLit)]=freeLit>0?1:-1;
      ++hints;
    }
    if (!std::cin || h || !conflict) return 4;
    empty=c.empty(); formula.push_back(std::move(c));
  }
  if (!std::cin.eof() || !empty) return 5;
  std::cout<<"{\"unsat\":true,\"variables\":"<<n<<",\"input_clauses\":"<<m<<",\"verified_steps\":"
    <<formula.size()-1-m<<",\"proof_literals\":"<<proofLiterals<<",\"verified_unit_hints\":"<<hints<<",\"final_empty\":true}\n";
}
