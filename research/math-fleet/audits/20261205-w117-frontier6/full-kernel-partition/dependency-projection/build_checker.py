"""Specialize the existing source-formula watcher with chronological decision-dependency tracking."""
from pathlib import Path
D=Path(__file__).resolve().parent
s=(D.parents[1]/'original_tree.cpp').read_text().replace('#include <bit>','#include <bit>\n#include <bitset>\n#include <algorithm>')
s=s[:s.index('    int choose() const')]+s[s.index('public:\n    explicit Search'):]
s=s.replace('    bool enqueue(int l) {','''    using Support = std::bitset<279>;
    std::array<int,279> reason{};
    int conflict = -1;
    std::vector<std::uint16_t> tape;
    std::vector<std::size_t> first;
    std::size_t left_skips=0, right_skips=0, forced=0, early=0;
    bool enqueue(int l,int parent=-1) {''')
s=s.replace('trail.push_back(l);','reason[v]=parent; trail.push_back(l);')
s=s.replace('if (!enqueue(companion)) return false;','if (!enqueue(companion,id)) { conflict=id; return false; }')
s=s.replace('if(!enqueue(r.xs[0]))','if(!enqueue(r.xs[0],id))')
start=s.index('    bool run(const std::vector<int>')
s=s[:start]+'''
    Support conflict_support() {
        if (conflict<0) throw std::logic_error("missing conflict reason");
        Support required, decisions;
        for (int x: clauses[conflict].xs) {
            if(state(x)!=-1)throw std::logic_error("conflict row is not false");
            required.set(std::abs(x));
        }
        for(auto t=trail.rbegin();t!=trail.rend();++t) {
            const int lit=*t, v=std::abs(lit);
            if(!required.test(v))continue;
            required.reset(v);
            const int id=reason[v];
            if(id<0) {decisions.set(v);continue;}
            bool found=false;
            for (int x:clauses[id].xs) {
                if(x==lit){found=true;continue;}
                if(state(x)!=-1)throw std::logic_error("nonchronological source reason");
                required.set(std::abs(x));
            }
            if(!found)throw std::logic_error("reason lacks target literal");
        }
        if(required.any())throw std::logic_error("unexplained assignment");
        return decisions;
    }
    Support project(std::size_t root) {
        ++visits;
        if(!units()) {if(tape[root])++early;program.push_back(0);return conflict_support();}
        const unsigned v=tape[root];
        if(!v)throw std::logic_error("uncertified source leaf");
        const std::size_t no=root-1, yes=first[no]-1, mark=trail.size(), at=program.size();
        if(state(v)!=0){++forced;return project(state(v)>0?yes:no);}
        if(!enqueue(v))throw std::logic_error("positive decision");
        Support y=project(yes);undo(mark);
        if(!y.test(v)){++left_skips;return y;}
        const std::size_t right_start=program.size();
        if(!enqueue(-int(v)))throw std::logic_error("negative decision");
        Support n=project(no);undo(mark);
        if(!n.test(v)){
            ++right_skips;
            program.erase(program.begin()+at,program.begin()+right_start);
            return n;
        }
        y|=n;y.reset(v);program.push_back(v);return y;
    }
    bool run(const std::vector<int>& guard,std::istream& input,std::ostream& out) {
        for(int lo,hi;(lo=input.get())!=EOF;){
            hi=input.get();if(hi<0)throw std::logic_error("truncated opcode");
            const int v=lo+256*hi;if(v>278)throw std::logic_error("out-of-range opcode");
            const auto i=tape.size();tape.push_back(v);
            if(!v){first.push_back(i);continue;}
            if(i==0||first[i-1]==0)throw std::logic_error("underfilled postfix stack");
            first.push_back(first[first[i-1]-1]);
        }
        if(tape.empty()||first.back()!=0)throw std::logic_error("non-singleton final stack");
        for(int v:guard){if(!enqueue(v))throw std::runtime_error("inconsistent source guard");}
        auto support=project(tape.size()-1);
        for(auto v:program){out.put(v&255);out.put(v>>8);}
        std::cout<<"{\\"source_ops\\":"<<tape.size()<<",\\"projected_ops\\":"<<program.size()<<",\\"visited\\":"<<visits
                 <<",\\"left_backjumps\\":"<<left_skips<<",\\"right_backjumps\\":"<<right_skips
                 <<",\\"forced_pivots\\":"<<forced<<",\\"early_conflicts\\":"<<early<<",\\"root_support\\":[";
        bool comma=false;
        for(int v:guard)if(support.test(std::abs(v))){
            if(comma)std::cout<<",";
            std::cout<<v; comma=true;support.reset(std::abs(v));
        }
        if(support.any())throw std::logic_error("root support escaped the guard");
        std::cout<<"]}\\n";
        return true;
    }
};

int main(int argc,char**argv) {
    if(argc<4)return 2;
    std::ifstream cnf(argv[1]),in(argv[2],std::ios::binary);
    std::ofstream out(argv[3],std::ios::binary);
    if(!cnf||!in||!out)return 2;
    std::vector<int> guard;
    for(int i=4;i<argc;++i)guard.push_back(std::stoi(argv[i]));
    Search solver(0);solver.input(cnf);return solver.run(guard,in,out)?0:3;
}
'''
(D/'project.cpp').write_text(s)
