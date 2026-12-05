#include <array>
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

struct Clause { std::vector<int> literals; };
int main(int argc, char **argv) {
  if (argc != 3) return 2;
  std::ifstream cnf(argv[1]), cases(argv[2]);
  std::string line, a, b; int vars, n;
  std::getline(cnf, line); std::istringstream header(line); header >> a >> b >> vars >> n;
  if (a != "p" || b != "cnf" || vars != 1040 || n != 35750) return 3;
  std::vector<Clause> base;
  while(std::getline(cnf,line)) {
    std::istringstream row(line); Clause c; int l; while(row >> l && l) c.literals.push_back(l);
    if(c.literals.empty()) return 4;
    base.push_back(c);
  }
  if ((int)base.size()!=n) return 5;
  while(std::getline(cases,line)) {
    std::istringstream target(line); std::string code; target>>code;
    std::vector<signed char> val(vars+1,0); int lit, units=0, passes=0, conflict=-1;
    while(target>>lit) {val[abs(lit)]=(lit>0?1:-1); units++;}
    int prev=-1;
    while (units!=prev && conflict<0) {
      prev=units; passes++;
      for(unsigned j=0;j<base.size();j++) {
        int free=0, last=0; bool sat=false;
        for(int k:base[j].literals) {int t=val[abs(k)]*(k>0?1:-1);if(t>0){sat=true;break;} if(!t){free++;last=k;}}
        if(sat)continue; if(free==0){conflict=int(j)+1;break;}
        if(free==1){val[abs(last)]=(last>0?1:-1);units++;}
      }
    }
    std::cout << code << ' ' << conflict << ' ' << units << ' ' << passes << '\n';
  }
}
