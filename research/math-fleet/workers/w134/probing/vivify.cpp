// Strengthen each RUP lemma using only antecedents already checked and retained.
#include "rup_database.hpp"
#include <set>

int main(int argc,char **argv) {
    if(argc!=3) return 2;
    std::ifstream input(argv[1]);std::ofstream output(argv[2]);
    int vars,total,base;input>>vars>>total>>base;
    Database db(vars);
    int removed=0,shortened=0;
    for(int i=0;i<total;++i) {
        int v;
        std::vector<int> c;
        while(input>>v && v) c.push_back(v);
        if(i<base) { db.add(std::move(c));continue; }
        // Testing a shorter clause assumes fewer false literals in propagation.
        int bound=db.clauses.size();
        std::vector<int> smaller;
        int old=c.size();
        for(int j=static_cast<int>(c.size())-1;j>=0;--j) {
            smaller=c;
            smaller.erase(smaller.begin()+j);
            if(db.propagate(smaller,bound)>=0) c.swap(smaller);
        }
        int conflict=db.propagate(c,bound);
        if(conflict<0) {
            std::cerr<<"failed to re-prove original learned clause at "<<i<<"\n";
            return 3;
        }
        std::vector<int> hints=db.trace(conflict);
        output<<i;
        for(int x:c) output<<" "<<x;
        output<<" 0";
        for(int x:hints) output<<" "<<x;
        output<<"\n";
        removed+=old-int(c.size());shortened+=old>int(c.size());
        bool done=c.empty();
        db.add(std::move(c));
        if(done) {
            std::cout<<"strengthened "<<shortened<<" lemmas, removed "<<removed<<" literals, final index "<<i<<"\n";
            break;
        }
    }
}
