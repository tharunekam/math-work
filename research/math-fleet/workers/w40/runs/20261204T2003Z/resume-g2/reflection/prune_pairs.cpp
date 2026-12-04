// Restrict both previously checked leaf trees to the simultaneous original/reflected cells.
#include "pruner.hpp"
#include <map>

struct Prepared {
    vector<int> tree;
    vector<size_t> end;
};

int main(int argc,char **argv) {
    if (argc!=6) return 2;
    try {
        Pruner p;
        if (!p.solver.read(argv[1]) || !p.solver.propagate()) throw runtime_error("invalid canonical base");
        const size_t base=p.solver.trail.size();
        ifstream mapping(argv[2]), in(argv[3]);
        ofstream out(argv[5]);
        vector<int> reversal(1,0);
        for(int v;mapping>>v;)reversal.push_back(v);
        if(reversal.size()!=size_t(p.solver.n+1))throw runtime_error("missing variable reversal");
        for(int i=1;i<=p.solver.n;++i)if(reversal.at(reversal[i])!=i)throw runtime_error("not an involution");
        map<string,Prepared> stored;
        auto prepare=[&](const string &n) {
            if(stored.count(n))return;
            p.src.clear();p.end.clear();
            p.read_tree((string(argv[4])+"/"+n+"/stage6.tree").c_str());
            stored[n]={p.src,p.end};
            for(int &l:p.src)l=(l<0?-1:1)*reversal[abs(l)];
            stored["r"+n]={p.src,p.end};
        };
        auto restrict=[&](const string &n,const vector<int>& units) {
            p.src=stored.at(n).tree;p.end=stored.at(n).end;
            bool viable=true;
            for(int l:units)if(!p.solver.enqueue(l)){viable=false;break;}
            p.result.clear();p.visit(0,viable);
            p.solver.backtrack(base);return p.result;
        };
        string line;
        while(getline(in,line)) {
            istringstream row(line);string n,m;row>>n>>m;
            vector<int> units;for(int l;row>>l;)units.push_back(l);
            prepare(n);prepare(m);
            auto left=restrict(n,units),right=restrict("r"+m,units);
            const auto &result=left.size()<=right.size()?left:right;
            out<<n<<' '<<m<<' '<<left.size()/2<<' '<<right.size()/2;
            for(int v:result)out<<' '<<v;
            out<<'\n';
        }
    } catch(const exception &e) {cerr<<e.what()<<'\n';return 1;}
}
