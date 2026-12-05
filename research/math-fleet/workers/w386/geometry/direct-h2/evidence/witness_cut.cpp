#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using Clause=std::vector<int>;
struct DB {
  std::vector<Clause> rows;
  int n=1040;
  bool run(const Clause &assumptions, Clause* outHints=nullptr, Clause* outAss=nullptr) const {
    std::vector<signed char> v(n+1,0);
    std::vector<int> why(n+1,-1),seq;
    for(int a:assumptions){ v[abs(a)]=(a>0?1:-1); why[abs(a)]=-2; }
    int conflict=-1;
    for(bool progress=true;progress&&conflict<0;){
      progress=false;
      for(int i=0;i<(int)rows.size();++i){
        int free=0,last=0;bool sat=false;
        for(int l:rows[i]){int s=v[abs(l)]*(l>0?1:-1);if(s>0){sat=true;break;} if(!s){free++;last=l;if(free==2)break;}}
        if(sat||free>=2)continue;
        if(!free){conflict=i;break;}
        v[abs(last)]=(last>0?1:-1);why[abs(last)]=i;seq.push_back(abs(last));progress=true;
      }
    }
    if(conflict<0)return false;
    if(!outHints&&!outAss)return true;
    std::vector<bool> needed(n+1,false);
    for(int l:rows[conflict])needed[abs(l)]=true;
    Clause rev;
    for(auto it=seq.rbegin();it!=seq.rend();++it)if(needed[*it]){
      int row=why[*it];rev.push_back(row+1);
      for(int l:rows[row])if(abs(l)!=*it)needed[abs(l)]=true;
    }
    if(outHints){outHints->assign(rev.rbegin(),rev.rend());outHints->push_back(conflict+1);}
    if(outAss){outAss->clear();for(int l:assumptions)if(needed[abs(l)])outAss->push_back(l);}
    return true;
  }
};

struct Witness {std::string tag; Clause lits;};
int main(int argc,char**argv) {
  if(argc!=6)return 2;
  std::ifstream cnf(argv[1]), ws(argv[2]);std::ofstream proof(argv[3]), rem(argv[4]);int maxRounds=std::stoi(argv[5]);
  DB db;std::string line;std::getline(cnf,line);if(line!="p cnf 1040 35750")return 3;
  while(std::getline(cnf,line)){std::istringstream s(line);Clause row;int l;while(s>>l&&l)row.push_back(l);db.rows.push_back(row);}
  if(db.rows.size()!=35750)return 4;
  std::vector<Witness> candidates;
  while(std::getline(ws,line)){std::istringstream s(line);Witness w;s>>w.tag;int a;while(s>>a)w.lits.push_back(a);if(w.lits.size()!=10)return 5;candidates.push_back(w);}
  std::set<Clause> seen;
  for(int round=0;round<maxRounds;round++){
    std::vector<Witness> next;int old=(int)db.rows.size();
    for(const auto &w:candidates){
      Clause h,small;if(!db.run(w.lits,&h,&small)){next.push_back(w);continue;}
      for(size_t i=0;i<small.size();){
        Clause probe=small;probe.erase(probe.begin()+i);Clause smaller;
        if(db.run(probe,nullptr,&smaller))small=smaller;else i++;
      }
      if(!db.run(small,&h,nullptr))return 6;
      Clause c;for(int x:small)c.push_back(-x);
      std::sort(c.begin(),c.end());
      if(seen.insert(c).second){
        db.rows.push_back(c);
        proof<<db.rows.size();for(int x:c)proof<<' '<<x;proof<<" 0";for(int x:h)proof<<' '<<x;proof<<" 0\n";
      }
    }
    std::cout<<"round "<<round<<" prior "<<candidates.size()<<" new clauses "<<(db.rows.size()-old)<<" remaining "<<next.size()<<std::endl;
    candidates.swap(next);if((int)db.rows.size()==old||candidates.empty())break;
  }
  for(auto &w:candidates){rem<<w.tag;for(int a:w.lits)rem<<' '<<a;rem<<'\n';}
}
