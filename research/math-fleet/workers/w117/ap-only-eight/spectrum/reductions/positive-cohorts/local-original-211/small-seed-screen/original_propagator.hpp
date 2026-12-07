#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Clause = std::vector<int>;
using Valuation = std::array<int8_t, 279>;

struct Propagator {
    std::vector<Clause> clauses;
    std::vector<uint16_t> lengths;
    std::array<std::vector<int>, 557> occurs;
    std::vector<int> units;

    void insert(Clause c) {
        int id = static_cast<int>(clauses.size());
        if (c.empty()) throw std::runtime_error("empty input clause");
        for (int x : c) {
            if (!x || std::abs(x)>278) throw std::runtime_error("invalid signed literal");
            occurs.at(278+x).push_back(id);
        }
        if (c.size()==1) units.push_back(c[0]);
        lengths.push_back(c.size());
        clauses.push_back(std::move(c));
    }

    bool propagate(const Clause &guard, Valuation &state) const {
        state.fill(0);
        auto left = lengths;
        Clause trail;
        auto assign = [&](int x) {
            int v=std::abs(x), value=x>0 ? 1 : -1;
            if (state[v]) return state[v]==value;
            state[v]=value;
            trail.push_back(x);
            return true;
        };
        for (int x : guard) if (!assign(x)) return false;
        for (int x : units) if (!assign(x)) return false;
        for (size_t t=0; t<trail.size(); ++t) {
            int lit=trail[t];
            for (int id : occurs.at(278-lit)) {
                if (--left[id]>1) continue;
                bool satisfied=false;
                int unit=0;
                for (int x : clauses[id]) {
                    int value = state[std::abs(x)] * (x>0 ? 1 : -1);
                    if (value>0) { satisfied=true; break; }
                    if (value==0) unit=x;
                }
                if (!satisfied && (!unit || !assign(unit))) return false;
            }
        }
        return true;
    }
};

static std::vector<Clause> read_rows(std::istream &f) {
    std::vector<Clause> rows;
    std::string line;
    while (std::getline(f,line)) {
        if (line.empty() || line[0]=='p' || line[0]=='c') continue;
        std::istringstream s(line);
        Clause row;
        int x;
        while (s>>x && x) row.push_back(x);
        if (row.empty()) throw std::runtime_error("malformed row");
        rows.push_back(std::move(row));
    }
    return rows;
}
