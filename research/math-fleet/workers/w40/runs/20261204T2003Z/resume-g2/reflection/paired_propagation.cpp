// Unit-propagate the union of the original and reflected branch signs.
// Report only the input clauses needed for the discovered contradiction, in derivation order.
#include <algorithm>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <functional>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    std::ifstream cnf(argv[1]), assumptions(argv[2]);
    std::ofstream output(argv[3]);
    if (!cnf || !assumptions || !output) return 2;
    std::string line, source, reflected;
    int variables=0;
    std::vector<std::vector<int>> clauses;
    while (std::getline(cnf,line)) {
        if (line.empty() || line[0]=='c') continue;
        std::istringstream in(line);
        if (line[0]=='p') {std::string p,kind; in>>p>>kind>>variables; continue;}
        clauses.emplace_back();
        for (int lit; in>>lit && lit;) clauses.back().push_back(lit);
    }
    auto id = [](int l){return 2*std::abs(l)+(l>0);};
    std::vector<std::vector<int>> occurrence(2*variables+2);
    std::vector<int> fixed;
    for (size_t i=0;i<clauses.size();++i) {
        for (int l:clauses[i]) occurrence[id(l)].push_back(i);
        if (clauses[i].size()==1) fixed.push_back(i);
    }
    while (std::getline(assumptions,line)) {
        std::istringstream in(line);
        in>>source>>reflected;
        std::vector<int> assignment(variables+1), reason(variables+1,-1), used(clauses.size()), steps;
        std::deque<int> queue;
        auto enqueue=[&](int l,int cause) {
            int &v=assignment[std::abs(l)];
            if (v==l) return true;
            if (v==-l) return false;
            v=l;reason[std::abs(l)]=cause;queue.push_back(l);return true;
        };
        for (int l;in>>l;) if (!enqueue(l,-1)) return 3;
        int conflict=-1;
        for (int i:fixed) if (!enqueue(clauses[i][0],i)) {conflict=i;break;}
        while (!queue.empty() && conflict<0) {
            int l=queue.front();queue.pop_front();
            for (int i:occurrence[id(-l)]) {
                int unassigned=0,last=0;
                bool satisfied=false;
                for (int k:clauses[i]) {
                    int val=assignment[std::abs(k)];
                    if (val==k) {satisfied=true;break;}
                    if (!val) {++unassigned;last=k;}
                }
                if (satisfied || unassigned>=2) continue;
                if (!unassigned) {conflict=i;break;}
                if (!enqueue(last,i)) return 4;
            }
        }
        if (conflict<0) {output<<source<<" "<<reflected<<" open\n";continue;}
        std::function<void(int,int)> explain=[&](int c,int consequence) {
            if(c<0 || used[c])return;
            used[c]=1;
            for(int l:clauses[c]) if (l!=consequence) {
                if (assignment[std::abs(l)]!=-l) std::abort();
                explain(reason[std::abs(l)],-l);
            }
            steps.push_back(c);
        };
        explain(conflict,0);
        output<<source<<" "<<reflected<<" closed";
        for(int c:steps)output<<" "<<c;
        output<<"\n";
    }
    return 0;
}
