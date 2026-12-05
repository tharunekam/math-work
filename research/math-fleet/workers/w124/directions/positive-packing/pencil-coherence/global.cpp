// Exact-cover search of all legal residual six-blocks after a prescribed partial packing.
#define PENCIL_LOCAL_LIBRARY
#include "local.cpp"

struct Global : Local {
    int column[67][67]{};
    explicit Global(const Available &s) : Local(s, 1) {
        nodes = {{0, 0, 0, 0, 0, 0}};
        degrees = {0};
        for (int p = 1; p <= 66; ++p) for (int q = std::max(p + 1, 14); q <= 66; ++q) {
            if (!(s.adjacent[p] & bit(q))) continue;
            int i = nodes.size();
            column[p][q] = i;
            nodes.push_back({i - 1, 0, i, i, i, -1});
            nodes[i - 1].right = i;
            nodes[0].left = i;
            degrees.push_back(0);
        }
    }
    void place(Mask outer, int x) {
        Row row{};
        int k = 0;
        if (x) row[k++] = x;
        for (Mask m = outer; m; m &= m - 1) row[k++] = lowest(m);
        assert(k == 6);
        int first = nodes.size();
        for (int i = 1; i < 6; ++i) for (int j = 0; j < i; ++j) {
            int c = column[row[j]][row[i]];
            assert(c > 0);
            int index = nodes.size(), prev = nodes[c].up;
            nodes.push_back({index - 1, index + 1, prev, c, c, int(options.size())});
            nodes[prev].down = index;
            nodes[c].up = index;
            ++degrees[c];
        }
        nodes[first].left = int(nodes.size()) - 1;
        nodes.back().right = first;
        options.push_back(row);
    }
    void visit(Mask allowed, Mask selected, int left, int x) {
        if (!left) { place(selected, x); return; }
        while (std::popcount(allowed) >= left) {
            int p = lowest(allowed);
            allowed &= allowed - 1;
            visit(allowed & state.adjacent[p], selected | bit(p), left - 1, x);
        }
    }
    void rows() {
        for (int x = 1; x <= 13; ++x) if (state.tangent_left[x]) visit(state.adjacent[x], 0, 5, x);
        if (state.exterior_left <= 0) return;
        Mask allowed = Outside, chosen = 0;
        for (int p = 14; p <= 66; ++p) {
            if (!state.capacity[p]) allowed &= ~bit(p);
            if (state.capacity[p] == state.exterior_left) {
                if (!(allowed & bit(p))) return;
                chosen |= bit(p);
                allowed &= state.adjacent[p];
            }
        }
        int need = 6 - std::popcount(chosen);
        if (need >= 0) visit(allowed, chosen, need, 0);
    }
};

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    std::ifstream table_in(argv[1]), ids_in(argv[2]);
    std::array<Row, 143> table{};
    for (auto &b : table) for (int &p : b) { table_in >> p; assert(table_in); }
    std::array<bool, 143> keep{};
    int active = 0;
    for (int i; ids_in >> i;) { assert(i >= 1 && i <= 143 && !keep[i-1]); keep[i-1] = true; ++active; }
    Available seed;
    for (int i = 0; i < 143; ++i) if (keep[i]) assert(seed.insert(table[i], i < 26));
    Global problem(seed);
    problem.limit = std::stoi(argv[3]);
    problem.rows();
    int universe = int(problem.degrees.size())-1;
    assert(universe == 2145 - 15 * active);
    bool complete = problem.solve();
    std::cout << "{\"partial_blocks\":" << active << ",\"remaining_pairs\":" << universe
              << ",\"total_rows\":" << problem.options.size() << ",\"budget\":" << problem.limit
              << ",\"nodes\":" << problem.visited << ",\"result\":\""
              << (complete ? "COMPLETE" : (problem.visited > problem.limit ? "NODE_LIMIT" : "INFEASIBLE")) << "\"}\n";
    if (complete) {
        std::ofstream out(argv[4]);
        for (int i = 0; i < 143; ++i) if (keep[i]) {
            for (int p : table[i]) out << p << ' ';
            out << '\n';
        }
        for (auto &row : problem.result) { for (int p : row) out << p << ' '; out << '\n'; }
        out.close();
        if (!out) return 4;
    }
}
