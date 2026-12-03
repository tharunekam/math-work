// Specialized from the repository's independent coloring DPLL (review PR 54).
// Source commit 7df750fb8c9406f028bb0208ce02aa54b1b08b56, blob fd4f05eefe89be5c226a99018a9b47db7ba54989.
// Emit one split variable per unresolved BCP node, in red-then-blue preorder.
// Positive literal x+1 colors x red, negative literal colors x blue.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

using Clause = std::vector<int>;
using Board = std::array<int8_t, 219>;
std::vector<Clause> formula;
std::array<std::vector<int>, 437> falsified_by;
std::ofstream trace;
long nodes=0, splits=0, conflicts=0, units=0;
int max_depth=0, red_clauses, blue_clauses;

void append(Clause c) {
    int id=formula.size();
    for (int l:c) falsified_by[218-l].push_back(id);
    formula.push_back(std::move(c));
}

int value(const Board& assignment,int lit) {
    return (lit>0 ? 1 : -1)*assignment[std::abs(lit)];
}

bool refute(Board board, std::vector<int> pending,int depth) {
    ++nodes;
    max_depth=std::max(depth,max_depth);

    for (size_t i=0;i<pending.size();++i) {
        for (int id:falsified_by[218+pending[i]]) {
            const auto& clause=formula[id];
            bool satisfied=false;
            int count=0,last=0;
            for (int lit:clause) {
                int v=value(board,lit);
                if (v>0) { satisfied=true; break; }
                if (!v) { ++count; last=lit; }
            }
            if (satisfied || count>1) continue;
            if (!count) {

                ++conflicts;
                return true;
            }
            board[std::abs(last)]=(last>0 ? 1 : -1);
            pending.push_back(last);

            ++units;
        }
    }
    // Branch using generic short unsatisfied positive clauses. Blue is the
    // default for any leftover point once every positive clause already holds.
    std::array<int,219> score{};
    for (int id=red_clauses;id<red_clauses+blue_clauses;++id) {
        int unknown=0;
        bool satisfied=false;
        for (int lit:formula[id]) {
            if (board[lit]>0) {satisfied=true; break;}
            if (!board[lit]) ++unknown;
        }
        if (!satisfied) {
            assert(unknown>=2);
            for (int lit:formula[id])
                if (!board[lit]) score[lit]+=1<<(15-unknown);
        }
    }
    int x=std::max_element(score.begin(),score.end())-score.begin();
    if (!score[x]) return false; // Extending the assignment by blue satisfies every clause.
    ++splits;
    trace.put(static_cast<char>(x));
    if (!trace) std::abort();
    board[x]=1;
    if (!refute(board,{x},depth+1)) return false;
    board[x]=-1;
    return refute(board,{-x},depth+1);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int p = std::atoi(argv[1]);
    if (p != 117 && p != 118) return 2;
    trace.open(argv[2],std::ios::binary);
    if (!trace) return 2;
    for(int a=0;a<218;++a)
        for(int d=1;a+2*d<218;++d)
            append({-(a+1),-(a+d+1),-(a+2*d+1)});
    red_clauses=formula.size();
    for(int a=0;a<218;++a)
        for(int d=1;a+14*d<218;++d) {
            Clause c;
            for(int j=0;j<15;++j) c.push_back(a+j*d+1);
            append(c);
        }
    blue_clauses=formula.size()-red_clauses;
    std::vector<int> initial={p+1,218};
    for(int i=108;i<p;++i) initial.push_back(-(i+1));
    Board board{};
    for(int lit:initial) {
        append({lit});
        board[std::abs(lit)]=(lit>0 ? 1 : -1);
    }
    units+=initial.size();
    bool closed=refute(board,initial,0);
    trace.close();
    if (!trace) return 3;
    std::cout<<"{\"first_red\":"<<p<<",\"unsat\":"<<(closed?"true":"false")<<",\"red_clauses\":"<<red_clauses
             <<",\"blue_clauses\":"<<blue_clauses<<",\"unit_clauses\":"<<initial.size()
             <<",\"nodes\":"<<nodes<<",\"splits\":"<<splits<<",\"conflict_leaves\":"<<conflicts
             <<",\"unit_steps\":"<<units<<",\"max_depth\":"<<max_depth<<"}\n";
    return closed ? 0 : 1;
}
