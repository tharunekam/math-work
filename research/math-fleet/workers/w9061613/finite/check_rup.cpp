#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

struct Clause {
    std::vector<int> literals;
    bool live = false;
};

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    std::ifstream input(argv[1]), proof(argv[2]);
    std::string line;
    char p; std::string cnf; int vars, count;
    if (!(input >> p >> cnf >> vars >> count) || p != 'p' || cnf != "cnf" || vars < 1 || count < 0)
        throw std::runtime_error("bad DIMACS header");
    std::vector<Clause> clauses(count + 1);
    auto valid = [&](int x) { return x != 0 && x >= -vars && x <= vars; };
    for (int i = 1; i <= count; ++i) {
        int x; clauses[i].live = true;
        while (input >> x && x) {
            if (!valid(x)) throw std::runtime_error("bad input literal");
            clauses[i].literals.push_back(x);
        }
        if (!input) throw std::runtime_error("truncated CNF");
    }
    std::vector<std::int8_t> valuation(vars + 1, 0);
    std::uint64_t additions = 0, hints = 0;
    bool empty = false;
    while (std::getline(proof,line)) {
        if (line.empty()) continue;
        std::istringstream row(line);
        int id; row >> id >> std::ws;
        if (!row || id < 1) throw std::runtime_error("bad proof line");
        if (row.peek() == 'd') {
            char deletion; int old;
            row >> deletion;
            while (row >> old && old) {
                if (old <= 0 || size_t(old) >= clauses.size() || !clauses[old].live)
                    throw std::runtime_error("bad deletion");
                clauses[old].live = false;
                std::vector<int>().swap(clauses[old].literals);
            }
            if (!row) throw std::runtime_error("truncated deletion");
            continue;
        }
        if (size_t(id) < clauses.size()) throw std::runtime_error("out-of-order addition");
        std::fill(valuation.begin(),valuation.end(),0);
        auto assign = [&](int lit) {
            int var = std::abs(lit), sign = lit > 0 ? 1 : -1;
            if (valuation[var] == -sign) return false;
            valuation[var] = sign;
            return true;
        };
        std::vector<int> literals;
        bool conflict = false;
        int x;
        while (row >> x && x) {
            if (!valid(x)) throw std::runtime_error("bad conclusion literal");
            literals.push_back(x);
            if (!assign(-x)) conflict = true;
        }
        if (!row) throw std::runtime_error("truncated conclusion");
        while (row >> x && x) {
            ++hints;
            if (x < 1 || size_t(x) >= clauses.size() || !clauses[x].live)
                throw std::runtime_error("nonpositive, missing or deleted RUP antecedent");
            if (conflict) continue;
            int unit = 0;
            for (int lit : clauses[x].literals) {
                auto current = valuation[std::abs(lit)];
                if (current == (lit > 0 ? 1 : -1)) throw std::runtime_error("satisfied RUP hint");
                if (current == 0) {
                    if (unit && unit != lit) throw std::runtime_error("nonunit RUP hint");
                    unit = lit;
                }
            }
            if (!unit) conflict = true;
            else if (!assign(unit)) conflict = true;
        }
        if (!row || !conflict) throw std::runtime_error("RUP did not derive contradiction");
        row >> std::ws;
        if (!row.eof()) throw std::runtime_error("trailing proof tokens");
        clauses.resize(size_t(id) + 1);
        clauses[id] = Clause{std::move(literals), true};
        ++additions;
        if (clauses[id].literals.empty()) empty = true;
    }
    if (!empty || !proof.eof()) throw std::runtime_error("no derived empty clause");
    std::cout << "{\"input\":" << count << ",\"variables\":" << vars
              << ",\"derived\":" << additions << ",\"positive_hints\":" << hints
              << ",\"empty\":true}\n";
}
