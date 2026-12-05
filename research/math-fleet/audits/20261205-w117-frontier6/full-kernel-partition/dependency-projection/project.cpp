#include <array>
#include <bit>
#include <bitset>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

// Produce an explicit binary coverage tree. Every zero leaf is verified independently
// using chronological original-clause RUP. Literals in this program use DIMACS numbering.
class Search {
    using Mask = std::array<std::uint64_t, 5>;
    struct Clause {
        std::vector<int> xs;
        std::array<int, 2> watch{0, 1};
    };
    struct WordRow {
        Mask bits{};
    };
    std::vector<Clause> clauses;
    std::array<std::vector<int>, 557> watching;
    std::vector<WordRow> positive;
    std::vector<int> trail;
    std::array<signed char, 279> value{};
    Mask red{}, blue{};
    std::size_t next = 0;
    std::uint64_t visits = 0;
    std::uint64_t limit;
    std::vector<std::uint16_t> program;

    static auto bit(int v) {return std::uint64_t(1) << ((v-1)%64);}
    static int word(int v) {return (v-1)/64;}
    int state(int l) const {return (l>0 ? 1 : -1)*value[std::abs(l)];}
    using Support = std::bitset<279>;
    std::array<int,279> reason{};
    int conflict = -1;
    std::vector<std::uint16_t> tape;
    std::vector<std::size_t> first;
    std::size_t left_skips=0, right_skips=0, forced=0, early=0;
    bool enqueue(int l,int parent=-1) {
        if (state(l) != 0) return state(l) > 0;
        const int v = std::abs(l);
        value[v] = l>0 ? 1 : -1;
        (l>0 ? red : blue)[word(v)] |= bit(v);
        reason[v]=parent; trail.push_back(l);
        return true;
    }
    void undo(std::size_t mark) {
        while (trail.size()>mark) {
            int l=trail.back(),v=std::abs(l);
            trail.pop_back(); value[v]=0;
            (l>0?red:blue)[word(v)] &= ~bit(v);
        }
        next=mark;
    }
    bool units() {
        while (next<trail.size()) {
            const int falsified=-trail[next++];
            auto &ids=watching[278+falsified];
            std::size_t k=0;
            while (k<ids.size()) {
                const int id=ids[k];
                auto &r=clauses[id];
                const int wi=r.xs[r.watch[0]]==falsified ? 0 : 1;
                const int other=r.watch[1-wi], companion=r.xs[other];
                if (state(companion)>0) {++k; continue;}
                int movable=-1;
                for (std::size_t j=0;j<r.xs.size();++j)
                    if (static_cast<int>(j)!=other && state(r.xs[j])>=0) {movable=j;break;}
                if (movable>=0) {
                    const int replacement=r.xs[movable];
                    r.watch[wi]=movable;
                    ids[k]=ids.back();ids.pop_back();
                    watching[278+replacement].push_back(id);
                } else {
                    if (!enqueue(companion,id)) { conflict=id; return false; }
                    ++k;
                }
            }
        }
        return true;
    }
public:
    explicit Search(std::uint64_t budget): limit(budget) {}
    void input(std::istream &in) {
        std::string header;std::getline(in,header);
        if (header!="p cnf 278 21602") throw std::invalid_argument("unexpected original DIMACS header");
        int l;
        while (in>>l) {
            Clause r;bool allpositive=true;
            while (l) {
                if (std::abs(l)>278) throw std::invalid_argument("unexpected variable");
                r.xs.push_back(l);if(l<0)allpositive=false;
                if (!(in>>l)) throw std::runtime_error("unterminated row");
            }
            if (r.xs.empty()) throw std::invalid_argument("empty base row");
            int id=clauses.size();
            if(r.xs.size()==1) {if(!enqueue(r.xs[0],id))throw std::invalid_argument("inconsistent base");}
            else {
                for(int k=0;k<2;++k) watching[278+r.xs[k]].push_back(id);
                if(allpositive) {WordRow row;for(int v:r.xs)row.bits[word(v)]|=bit(v);positive.push_back(row);}
            }
            clauses.push_back(std::move(r));
        }
        if(clauses.size()!=21602)throw std::invalid_argument("wrong original clause count");
    }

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
        std::cout<<"{\"source_ops\":"<<tape.size()<<",\"projected_ops\":"<<program.size()<<",\"visited\":"<<visits
                 <<",\"left_backjumps\":"<<left_skips<<",\"right_backjumps\":"<<right_skips
                 <<",\"forced_pivots\":"<<forced<<",\"early_conflicts\":"<<early<<",\"root_support\":[";
        bool comma=false;
        for(int v:guard)if(support.test(std::abs(v))){
            if(comma)std::cout<<",";
            std::cout<<v; comma=true;support.reset(std::abs(v));
        }
        if(support.any())throw std::logic_error("root support escaped the guard");
        std::cout<<"]}\n";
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
