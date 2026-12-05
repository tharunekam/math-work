#include "rup_database.hpp"

int main(int argc,char **argv) {
    if(argc!=3) return 2;
    std::ifstream input(argv[1]);std::ofstream output(argv[2]);
    int vars,total,base;
    input>>vars>>total>>base;
    Database db(vars);
    for(int i=0;i<total;i++) {
        int x;std::vector<int> row;
        while(input>>x && x) row.push_back(x);
        db.add(std::move(row));
    }
    for(int target=base;target<total;++target) {
        int left=base,right=target;
        // First attempt geometric source clauses alone. The binary probes keep learned ancestors early.
        if(db.propagate(db.clauses[target],base)==-1) {
            while(right-left>64) {
                int mid=left+(right-left)/2;
                if(db.propagate(db.clauses[target],mid)>=0) right=mid;
                else left=mid+1;
            }
        } else right=base;
        for(int bound:{right,target}) {
            int conflict=db.propagate(db.clauses[target],bound);
            if(conflict<0) return 3;
            auto hints=db.trace(conflict);
            output<<target;
            for(int h:hints) output<<' '<<h;
            output<<'\n';
        }
    }
}
