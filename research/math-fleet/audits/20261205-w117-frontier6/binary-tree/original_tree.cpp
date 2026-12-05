#include <array>
#include <bit>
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
    bool enqueue(int l) {
        if (state(l) != 0) return state(l) > 0;
        const int v = std::abs(l);
        value[v] = l>0 ? 1 : -1;
        (l>0 ? red : blue)[word(v)] |= bit(v);
        trail.push_back(l);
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
                    if (!enqueue(companion)) return false;
                    ++k;
                }
            }
        }
        return true;
    }
    int choose() const {
        std::array<int,279> score{};
        int shortest=std::numeric_limits<int>::max();
        for (const auto &r:positive) {
            bool hit=false;
            for (int w=0;w<5;++w) if ((r.bits[w]&red[w])!=0) {hit=true;break;}
            if (hit) continue;
            int n=0;
            for (int w=0;w<5;++w) n+=std::popcount(r.bits[w]&~blue[w]);
            if (n<2) throw std::logic_error("propagation not at fixed point");
            if (n>shortest) continue;
            if (n<shortest) {shortest=n;score.fill(0);}
            for (int w=0;w<5;++w) {
                auto xs=r.bits[w]&~blue[w];
                while (xs) {++score[w*64+std::countr_zero(xs)+1];xs&=xs-1;}
            }
        }
        int best=0;
        for (int i=1;i<=278;++i) if (score[i] && score[i]>=score[best]) best=i;
        return best;
    }
    bool descend(int depth) {
        if (++visits>limit) return false;
        if (!units()) {program.push_back(0);return true;}
        if (depth>=278) return false;
        int v=choose();
        if (!v) return false;
        std::size_t mark=trail.size();
        if (!enqueue(v) || !descend(depth+1)) return false;
        undo(mark);
        if (!enqueue(-v) || !descend(depth+1)) return false;
        undo(mark);
        program.push_back(v);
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
            if(r.xs.size()==1) {if(!enqueue(r.xs[0]))throw std::invalid_argument("inconsistent base");}
            else {
                for(int k=0;k<2;++k) watching[278+r.xs[k]].push_back(id);
                if(allpositive) {WordRow row;for(int v:r.xs)row.bits[word(v)]|=bit(v);positive.push_back(row);}
            }
            clauses.push_back(std::move(r));
        }
        if(clauses.size()!=21602)throw std::invalid_argument("wrong original clause count");
    }
    bool run(const std::vector<int> &guard,std::ofstream &out) {
        for(int l:guard) if(!enqueue(l))throw std::invalid_argument("inconsistent input guard");
        bool won=descend(0);
        if(won) for(auto op:program) {out.put(op&255);out.put(op>>8);}
        std::cout << "{\"complete\":" << (won?"true":"false") << ",\"visits\":" << visits
                  << ",\"operations\":" << (won?program.size():0) << "}\n";
        return won;
    }
};

int main(int argc,char **argv) {
    if(argc<4) return 2;
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2],std::ios::binary);
    if(!in||!out)return 2;
    Search search(std::stoull(argv[3]));search.input(in);
    std::vector<int> guard;
    for(int i=4;i<argc;++i)guard.push_back(std::stoi(argv[i]));
    return search.run(guard,out)?0:3;
}
