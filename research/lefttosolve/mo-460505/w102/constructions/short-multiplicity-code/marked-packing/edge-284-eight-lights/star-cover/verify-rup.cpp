#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Clause = std::vector<int>;

// CaDiCaL's binary LRAT uses unsigned LEB128 over sign-and-magnitude integers.
int next_integer(std::istream& file) {
    unsigned value = 0;
    for (unsigned shift = 0; shift < 31; shift += 7) {
        int byte = file.get();
        if (byte < 0) throw std::runtime_error("truncated proof");
        value |= unsigned(byte & 127) << shift;
        if (byte < 128) {
            int magnitude = int(value >> 1);
            return (value & 1) ? -magnitude : magnitude;
        }
    }
    throw std::runtime_error("oversized integer");
}

Clause read_sequence(std::istream& file) {
    Clause sequence;
    while (int item = next_integer(file)) sequence.push_back(item);
    return sequence;
}

int main(int argc, char** argv) {
    if (argc != 4) return 1;
    std::ifstream dimacs(argv[1]), proof(argv[3], std::ios::binary);
    std::string prefix, format;
    int variables, initial;
    if (!(dimacs >> prefix >> format >> variables >> initial) || prefix != "p" || format != "cnf")
        throw std::runtime_error("invalid DIMACS");
    std::vector<Clause> database(1);
    std::vector<bool> live(1, false);
    for (int i = 0; i < initial; ++i) {
        Clause clause;
        int lit;
        while (dimacs >> lit && lit) {
            if (std::abs(lit) > variables) throw std::runtime_error("invalid original literal");
            clause.push_back(lit);
        }
        if (!dimacs) throw std::runtime_error("truncated original clause");
        database.push_back(std::move(clause)); live.push_back(true);
    }
    int extra = std::stoi(argv[2]);
    if (extra < 1 || extra > variables) throw std::runtime_error("invalid root literal");
    database.push_back({extra}); live.push_back(true);
    if (int trailing; dimacs >> trailing) throw std::runtime_error("extra original clause");
    std::vector<int> stamp(variables+1), signs(variables+1);
    int added = 0, propagated = 0, contradictions = 0;
    bool final_empty = false;
    for (int op; (op = proof.get()) >= 0;) {
        if (op == 'd') {
            for (int id : read_sequence(proof)) {
                if (id <= 0 || id >= int(live.size()) || !live[id])
                    throw std::runtime_error("invalid deletion");
                live[id] = false;
            }
            continue;
        }
        if (op != 'a') throw std::runtime_error("unknown proof command");
        int id = next_integer(proof);
        if (id != int(database.size())) throw std::runtime_error("nonconsecutive addition");
        Clause clause = read_sequence(proof), hints = read_sequence(proof);
        ++added;
        bool conflict = false;
        auto assign = [&](int literal) {
            int v = std::abs(literal), sign = literal > 0 ? 1 : -1;
            if (v < 1 || v > variables) throw std::runtime_error("invalid derived literal");
            if (stamp[v] == added && signs[v] != sign) conflict = true;
            stamp[v] = added; signs[v] = sign;
        };
        for (int literal : clause) assign(-literal);
        for (int ref : hints) {
            if (ref <= 0 || ref >= id || !live[ref]) throw std::runtime_error("invalid non-RUP hint");
            if (conflict) continue;
            int unit = 0;
            for (int l : database[ref]) {
                int v = std::abs(l);
                if (stamp[v] == added) {
                    if ((l > 0 ? 1 : -1) == signs[v]) throw std::runtime_error("satisfied proof hint");
                } else {
                    if (unit && unit != l) throw std::runtime_error("nonunit proof hint");
                    unit = l;
                }
            }
            if (!unit) conflict = true;
            else { assign(unit); ++propagated; }
        }
        if (!conflict) throw std::runtime_error("missing RUP contradiction");
        ++contradictions;
        final_empty |= clause.empty();
        database.push_back(std::move(clause)); live.push_back(true);
    }
    if (!final_empty) throw std::runtime_error("proof never derived empty clause");
    std::cout << "UNSAT checked " << added << " learned clauses, " << propagated
              << " propagated units, " << contradictions << " contradictions\n";
}
