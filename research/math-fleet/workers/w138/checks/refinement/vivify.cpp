// Strengthen a positive-RUP refutation by unit propagation. Every emitted proof is replayed independently.
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Clause = std::vector<int>;

class Propagator {
    std::vector<Clause> clauses;
    std::vector<std::vector<int>> watches;
    std::vector<int> units, assignment, cause, trail;
    std::vector<unsigned> marked;
    unsigned epoch = 0;
    static int watch(int lit) { return 2 * std::abs(lit) + (lit < 0); }
    int value(int lit) const { return assignment[std::abs(lit)] * (lit > 0 ? 1 : -1); }
    void assign(int lit, int reason) {
        assignment[std::abs(lit)] = lit > 0 ? 1 : -1;
        cause[std::abs(lit)] = reason;
        trail.push_back(lit);
    }
    Clause antecedents(int conflict) {
        ++epoch;
        std::vector<int> pending{conflict};
        while (!pending.empty()) {
            const int row = pending.back();
            pending.pop_back();
            if (marked[row] == epoch) continue;
            marked[row] = epoch;
            for (int l : clauses[row]) {
                const int r = cause[std::abs(l)];
                if (value(l) < 0 && r != 0) pending.push_back(r);
            }
        }
        Clause result;
        for (int t : trail) {
            const int r = cause[std::abs(t)];
            if (r && marked[r] == epoch) result.push_back(r);
        }
        result.push_back(conflict);
        return result;
    }
public:
    explicit Propagator(int vars) : watches(2*vars+2), assignment(vars+1), cause(vars+1) {}
    void add(int id, const Clause &row) {
        if (static_cast<size_t>(id) >= clauses.size()) {
            clauses.resize(id+1);
            marked.resize(id+1);
        }
        clauses[id] = row;
        if (row.size() == 1) units.push_back(id);
        if (row.size() >= 2) {
            watches[watch(row[0])].push_back(id);
            watches[watch(row[1])].push_back(id);
        }
    }
    Clause prove(const Clause &c) {
        for (int t : trail) {
            assignment[std::abs(t)] = 0;
            cause[std::abs(t)] = 0;
        }
        trail.clear();
        for (int t : c) {
            if (value(t) > 0) throw std::runtime_error("tautological target");
            if (!value(t)) assign(-t, 0);
        }
        for (int r : units) {
            int t = clauses[r][0];
            if (value(t) < 0) return antecedents(r);
            if (!value(t)) assign(t, r);
        }
        for (size_t k=0; k<trail.size(); ++k) {
            int dead = -trail[k];
            auto &rows = watches[watch(dead)];
            for (size_t j=0; j<rows.size();) {
                int r = rows[j];
                auto &s = clauses[r];
                if (s[0] == dead) std::swap(s[0],s[1]);
                if (s[1] != dead) throw std::runtime_error("watch invariant");
                if (value(s[0]) > 0) { ++j; continue; }
                size_t x=2;
                while (x<s.size() && value(s[x])<0) ++x;
                if (x<s.size()) {
                    std::swap(s[1],s[x]);
                    watches[watch(s[1])].push_back(r);
                    rows[j]=rows.back();
                    rows.pop_back();
                } else {
                    if (value(s[0])<0) return antecedents(r);
                    if (!value(s[0])) assign(s[0],r);
                    ++j;
                }
            }
        }
        return {};
    }
};

int main(int argc, char **argv) {
    if (argc!=6) {std::cerr << "usage: vivify original.cnf original.lrat output.lrat input-ids max-percent\n"; return 2;}
    std::ifstream cnf(argv[1]), proof(argv[2]);
    std::ofstream out(argv[3]);
    if (!cnf || !proof || !out) return 2;
    std::string marker, kind;
    int vars, n;
    cnf>>marker>>kind>>vars>>n;
    if (marker!="p"||kind!="cnf") return 2;
    std::vector<bool> use(n+1);
    std::ifstream ids(argv[4]);
    int id;
    while (ids>>id) use.at(id)=true;
    const int ratio=std::stoi(argv[5]);
    if (ratio<=0) throw std::runtime_error("invalid proof-cost limit");
    Propagator engine(vars);
    for (int id=1;id<=n;++id) {
        Clause c;
        int x;
        while (cnf>>x && x!=0) c.push_back(x);
        if (use[id]) engine.add(id,c);
    }
    std::string line;
    size_t count=0,removed=0,queries=0;
    bool empty=false;
    while (std::getline(proof,line)) {
        std::istringstream in(line);
        int id,t;
        if (!(in>>id)) continue;
        Clause c,originalHints;
        while (in>>t && t!=0) c.push_back(t);
        while (in>>t && t!=0) originalHints.push_back(t);
        Clause active=c;
        Clause best=engine.prove(active);
        ++queries;
        if (best.empty()) throw std::runtime_error("RUP failed on original row "+std::to_string(id));
        if (originalHints.size()<best.size()) best=originalHints;
        for (size_t i=0;i<active.size();) {
            Clause trial=active;
            trial.erase(trial.begin()+i);
            Clause accept=engine.prove(trial);
            ++queries;
            if (!accept.empty() && 100*accept.size() <= static_cast<size_t>(ratio)*originalHints.size()+200) {
                active=std::move(trial);
                best=std::move(accept);
                ++removed;
            } else ++i;
        }
        out<<id<<' ';
        for (int l:active) out<<l<<' ';
        out<<"0 ";
        for (int r:best) out<<r<<' ';
        out<<"0\n";
        ++count;
        if (count%1000==0) std::cerr<<count<<" rows, "<<removed<<" literals removed\n";
        if (active.empty()) {empty=true; break;}
        engine.add(id,active);
    }
    std::cerr<<"Completed "<<count<<" rows and "<<queries<<" propagation queries, shortened by "<<removed<<" literals\n";
    return empty ? 0 : 1;
}
