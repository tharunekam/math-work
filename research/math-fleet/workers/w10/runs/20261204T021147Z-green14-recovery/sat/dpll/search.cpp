// Binary DPLL for the monotone positive packing clauses and negative AP clauses.
// A zero-cost leaf marker means unit propagation conflicts: a generic replay
// can skip the leaf without reading a byte. Every open node supplies its split.
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Mask = std::array<Word,4>;
using Live = std::array<Word,25>;
using Clock = std::chrono::steady_clock;

static bool test(const Mask& m, int v) { return (m[v / 64] >> (v % 64)) & 1; }
template <class M> static void mark(M& m, int v) { m[v / 64] |= Word(1) << (v % 64); }
template <class F> static void each(const Mask& m, F fn) {
    for (int w = 0; w < 4; ++w)
        for (Word x = m[w]; x; x &= x - 1) fn(64*w + std::countr_zero(x));
}

struct State {
    Mask red{}, blue{};
    Live live{};
};

struct Formula {
    int variables=0, clauseCount=0, posCount=0, liveWords=0;
    std::array<Live,256> hit{};
    std::array<Mask,256> forbiddenWith{};
    std::vector<Mask> third = std::vector<Mask>(256*256);
    std::vector<Mask> positive;
    std::vector<int> units;

    explicit Formula(const char* path) {
        std::ifstream in(path);
        std::string line;
        int seen=0;
        while (std::getline(in,line)) {
            if (line.empty() || line[0]=='c') continue;
            std::istringstream row(line);
            if (line[0]=='p') {
                std::string p,cnf;
                row >> p >> cnf >> variables >> clauseCount;
                if (p!="p" || cnf!="cnf" || variables<=0 || variables>255) throw std::runtime_error("header");
                continue;
            }
            int value=1; std::vector<int> c;
            while (row>>value && value) {
                if (std::abs(value)>variables) throw std::runtime_error("variable");
                c.push_back(value);
            }
            if (value || c.empty()) throw std::runtime_error("clause");
            ++seen;
            if (c.size()==1) { units.push_back(c[0]); continue; }
            for (int x:c) if ((x>0)!=(c[0]>0)) throw std::runtime_error("mixed sign");
            if (c[0]>0) {
                if (posCount>=25*64) throw std::runtime_error("too many positive clauses");
                Mask m{};
                for (int x:c) {mark(m,x-1); mark(hit[x-1],posCount);}
                positive.push_back(m); ++posCount;
            } else {
                for (int& x:c) x=-x-1;
                if (c.size()==2) {
                    mark(forbiddenWith[c[0]],c[1]); mark(forbiddenWith[c[1]],c[0]);
                } else if (c.size()==3) {
                    for (int i=0;i<3;++i) for (int j=0;j<3;++j)
                        if(i!=j) mark(third[256*c[i]+c[j]],c[3-i-j]);
                } else throw std::runtime_error("negative arity");
            }
        }
        if (seen!=clauseCount) throw std::runtime_error("count");
        liveWords=(posCount+63)/64;
    }

    bool addRed(State& s, int v) const {
        if(test(s.blue,v)) return false;
        if(test(s.red,v)) return true;
        Mask forced=forbiddenWith[v];
        each(s.red,[&](int other){
            const auto& m=third[256*v+other];
            for(int w=0;w<4;++w) forced[w]|=m[w];
        });
        mark(s.red,v);
        for(int w=0;w<4;++w) {
            if(forced[w]&s.red[w]) return false;
            s.blue[w]|=forced[w];
        }
        for(int w=0;w<liveWords;++w) s.live[w]&=~hit[v][w];
        return true;
    }

    bool initialize(State& s) const {
        for(int i=0;i<posCount;++i) mark(s.live,i);
        for(int l:units) if(l<0) mark(s.blue,-l-1);
        for(int l:units) if(l>0 && !addRed(s,l-1)) return false;
        return true;
    }
};

struct Search {
    const Formula& f;
    Clock::time_point start, end;
    std::ofstream out;
    std::uint64_t nodes=0, leaves=0, branches=0, unitReds=0;
    int peakDepth=0;
    enum class Result { Closed, Model, Timeout };
    Search(const Formula& f, int seconds, const char* file): f(f), start(Clock::now()),
        end(start+std::chrono::seconds(seconds)), out(file,std::ios::binary) {}

    // Exhaust the positive unit clauses. All negative unit consequences
    // have already been taken in addRed. Return -2 for a conflict and -1
    // if every positive clause already has a red witness.
    int choose(State& s) {
        while(true) {
            int bestSize=1000, unit=-1;
            Mask best{};
            for(int w=0;w<f.liveWords && unit<0;++w) {
                for(Word live=s.live[w];live;live&=live-1) {
                    int id=64*w+std::countr_zero(live);
                    const auto& clause=f.positive[id];
                    Mask free{};
                    int size=0;
                    for(int k=0;k<4;++k) {
                        free[k]=clause[k]&~s.blue[k];
                        size+=std::popcount(free[k]);
                    }
                    if(!size) return -2;
                    if(size==1) { each(free,[&](int v){unit=v;}); break; }
                    if(size<bestSize) {bestSize=size; best=free;}
                }
            }
            if(unit>=0) {
                ++unitReds;
                if(!f.addRed(s,unit)) return -2;
                continue;
            }
            if(bestSize==1000) return -1;
            int selected=-1, bestScore=-1;
            each(best,[&](int v){
                // Among hits of the shortest unsatisfied blue-progression
                // clause, prefer the strongest red and blue branch effects.
                State probe=s;
                int growth=0,hits=0;
                if(!f.addRed(probe,v)) growth=256;
                else for(int k=0;k<4;++k) growth+=std::popcount(probe.blue[k]&~s.blue[k]);
                for(int k=0;k<f.liveWords;++k) hits+=std::popcount(f.hit[v][k]&s.live[k]);
                int score=12*growth+hits;
                if(score>bestScore) {bestScore=score;selected=v;}
            });
            return selected;
        }
    }

    Result dfs(State& s, int depth) {
        ++nodes;
        if(depth>peakDepth) peakDepth=depth;
        if((nodes%1024)==0 && Clock::now()>end) return Result::Timeout;
        int v=choose(s);
        if(v==-2) {++leaves;return Result::Closed;}
        if(v==-1) return Result::Model;
        out.put(static_cast<char>(v+1)); ++branches;
        if(!out) throw std::runtime_error("hint write");
        State positive=s;
        if(f.addRed(positive,v)) {
            Result r=dfs(positive,depth+1);
            if(r!=Result::Closed) return r;
        } else { ++nodes; ++leaves; }
        mark(s.blue,v);
        return dfs(s,depth+1);
    }
};

int main(int argc,char** argv) {
    if(argc!=4) return 2;
    Formula formula(argv[1]);
    State initial;
    Search s(formula,std::stoi(argv[2]),argv[3]);
    auto result=formula.initialize(initial)?s.dfs(initial,0):Search::Result::Closed;
    s.out.close();
    auto elapsed=std::chrono::duration<double>(Clock::now()-s.start).count();
    auto status=result==Search::Result::Closed?"unsat":result==Search::Result::Model?"sat":"timeout";
    std::cout<<"{\"status\":\""<<status<<"\",\"seconds\":"<<elapsed<<",\"nodes\":"<<s.nodes
        <<",\"branch_hints\":"<<s.branches<<",\"closed_leaves\":"<<s.leaves
        <<",\"positive_units\":"<<s.unitReds<<",\"peak_depth\":"<<s.peakDepth<<"}\n";
}
