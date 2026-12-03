// Geometric search on 218 points. Rows are explicit 15-term progressions.
// Input is the actual candidate and red-point sets at each extracted Lean leaf.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
constexpr int board = 218;
constexpr int blocks = 4;
using Points = std::array<Word, blocks>;

bool has(const Points& s, int p) {
    return (s[p / 64] >> (p % 64)) & 1;
}
void include(Points& s, int p) { s[p/64] |= Word{1} << (p%64); }
void exclude(Points& s, int p) {
    if (p >= 0 && p < board) s[p/64] &= ~(Word{1} << (p%64));
}
struct State { Points red, possible; };
struct Row { Points points{}; };
using RowIds = std::vector<unsigned short>;
struct Counts {
    Word nodes=0, conflicts=0, forces=0, splits=0;
    int max_depth=0;
};

std::vector<Row> rows;
Word used=0, cap=0;
void make_rows() {
    for (int d=1; 14*d<board; ++d)
        for (int a=0; a+14*d<board; ++a) {
            Row row;
            for (int t=0; t<15; ++t) include(row.points,a+t*d);
            rows.push_back(row);
        }
}
bool hits(const Points& row, const Points& red) {
    for (int i=0;i<blocks;++i) if (row[i]&red[i]) return true;
    return false;
}
State mark_red(State s,int p) {
    if (!has(s.possible,p) || has(s.red,p)) throw std::runtime_error("bad branch point");
    for (int b=0; b<blocks; ++b)
        for (Word w=s.red[b]; w; w&=w-1) {
            int r=64*b+std::countr_zero(w);
            exclude(s.possible,2*r-p);
            exclude(s.possible,2*p-r);
            if ((r+p)%2==0) exclude(s.possible,(r+p)/2);
        }
    include(s.red,p);
    include(s.possible,p);
    return s;
}
// The two non-closure outcomes are recorded explicitly rather than reported as UNSAT.
enum class Outcome { closed, witness, fuel, cap };
Outcome search(const State& s,const RowIds& open,int depth,Counts& count) {
    if (used>=cap) return Outcome::cap;
    if (depth>=218) return Outcome::fuel;
    ++used; ++count.nodes; count.max_depth=std::max(count.max_depth,depth);
    if (open.empty()) return Outcome::witness;
    int best=16,chosen=-1;
    for (auto id:open) {
        const auto& row=rows[id].points;
        int n=0;
        for (int b=0;b<blocks;++b) n+=std::popcount(row[b]&s.possible[b]);
        if (n==0) { ++count.conflicts; return Outcome::closed; }
        if (n<best) {
            best=n;
            for (int b=0;b<blocks;++b)
                if (Word w=row[b]&s.possible[b]) {
                    chosen=64*b+std::countr_zero(w); break;
                }
        }
    }
    if (chosen<0) throw std::runtime_error("row selection failed");
    bool split=best>1;
    if (split) ++count.splits; else ++count.forces;
    RowIds next; next.reserve(open.size());
    for (auto id:open) if (!has(rows[id].points,chosen)) next.push_back(id);
    auto first=search(mark_red(s,chosen),next,depth+1,count);
    if (first!=Outcome::closed || !split) return first;
    State erased=s;
    exclude(erased.possible,chosen);
    return search(erased,open,depth+1,count);
}
int main(int argc,char** argv) {
    if (argc!=2) return 2;
    cap=std::stoull(argv[1]); make_rows();
    int p,id;
    while (std::cin>>p>>id) {
        State s{};
        for (auto& w:s.red) if (!(std::cin>>w)) return 2;
        for (auto& w:s.possible) if (!(std::cin>>w)) return 2;
        RowIds open;
        for (size_t i=0;i<rows.size();++i)
            if (!hits(rows[i].points,s.red)) open.push_back(static_cast<unsigned short>(i));
        Counts stat;
        auto outcome=search(s,open,0,stat);
        const char* status=(outcome==Outcome::closed?"closed":outcome==Outcome::witness?"witness":outcome==Outcome::fuel?"fuel":"cap");
        std::cout<<p<<' '<<id<<' '<<status<<' '<<stat.nodes<<' '<<stat.splits<<' '<<stat.forces<<' '<<stat.conflicts<<' '<<stat.max_depth<<std::endl;
        if (outcome!=Outcome::closed) break;
    }
    return 0;
}
