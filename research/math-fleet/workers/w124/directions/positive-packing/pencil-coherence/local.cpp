// Independent exact-cover completion of one point's pencil in a bounded six-block packing.
#define SUPPORTED_LIBRARY
#include "supported.cpp"
#include <limits>

struct Node { int left, right, up, down, col, row; };
struct Local {
    const Available &state;
    int point;
    std::array<int, 67> header{};
    std::vector<Node> nodes;
    std::vector<int> degrees;
    std::vector<Row> options, result;
    int visited = 0, limit = 0;
    Local(const Available &state, int point) : state(state), point(point) {
        nodes.push_back({0, 0, 0, 0, 0, 0});
        int columns = 0;
        for (int q = 1; q <= 66; ++q) {
            bool available = q >= 14 ? bool(state.adjacent[point] & bit(q))
                                     : point >= 14 && (state.adjacent[q] & bit(point));
            if (!available) continue;
            header[q] = ++columns;
            nodes.push_back({columns - 1, 0, columns, columns, columns, -1});
            nodes[columns - 1].right = columns;
        }
        nodes[0].left = columns;
        degrees.resize(columns + 1);
    }
    void store(Mask outer, int inner) {
        Row block{};
        int used = 0;
        if (inner) block[used++] = inner;
        for (Mask m = outer; m; m &= m - 1) block[used++] = lowest(m);
        assert(used == 6);
        int first = nodes.size();
        for (int q : block) {
            if (q == point) continue;
            int col = header[q];
            assert(col);
            int i = nodes.size(), top = nodes[col].up;
            nodes.push_back({i - 1, i + 1, top, col, col, int(options.size())});
            nodes[top].down = i;
            nodes[col].up = i;
            ++degrees[col];
        }
        nodes[first].left = int(nodes.size()) - 1;
        nodes.back().right = first;
        options.push_back(block);
    }
    void candidates(Mask allowed, Mask outer, int need, int inner) {
        if (need == 0) { store(outer, inner); return; }
        while (std::popcount(allowed) >= need) {
            int q = lowest(allowed);
            allowed &= allowed - 1;
            candidates(allowed & state.adjacent[q], outer | bit(q), need - 1, inner);
        }
    }
    void generate() {
        if (point <= 13) { candidates(state.adjacent[point], 0, 5, point); return; }
        for (int x = 1; x <= 13; ++x) {
            if (header[x]) candidates(state.adjacent[point] & state.adjacent[x], bit(point), 4, x);
        }
        if (state.exterior_left && state.capacity[point]) {
            Mask avail = state.adjacent[point], base = bit(point);
            for (int q = 14; q <= 66; ++q) {
                if (!state.capacity[q]) avail &= ~bit(q);
                else if (q != point && state.capacity[q] == state.exterior_left) {
                    if (!(avail & bit(q))) return;
                    base |= bit(q);
                    avail &= state.adjacent[q];
                }
            }
            int need = 6 - std::popcount(base);
            if (need >= 0) candidates(avail, base, need, 0);
        }
    }
    void cover(int col) {
        nodes[nodes[col].left].right = nodes[col].right;
        nodes[nodes[col].right].left = nodes[col].left;
        for (int row = nodes[col].down; row != col; row = nodes[row].down) {
            for (int e = nodes[row].right; e != row; e = nodes[e].right) {
                nodes[nodes[e].up].down = nodes[e].down;
                nodes[nodes[e].down].up = nodes[e].up;
                --degrees[nodes[e].col];
            }
        }
    }
    void uncover(int col) {
        for (int row = nodes[col].up; row != col; row = nodes[row].up) {
            for (int e = nodes[row].left; e != row; e = nodes[e].left) {
                nodes[nodes[e].up].down = e;
                nodes[nodes[e].down].up = e;
                ++degrees[nodes[e].col];
            }
        }
        nodes[nodes[col].left].right = col;
        nodes[nodes[col].right].left = col;
    }
    bool solve() {
        if (nodes[0].right == 0) return true;
        if (++visited > limit) return false;
        int best = nodes[0].right;
        for (int col = nodes[best].right; col; col = nodes[col].right) {
            if (degrees[col] < degrees[best]) best = col;
        }
        if (!degrees[best]) return false;
        cover(best);
        for (int row = nodes[best].down; row != best && visited <= limit; row = nodes[row].down) {
            for (int e = nodes[row].right; e != row; e = nodes[e].right) cover(nodes[e].col);
            if (solve()) { result.push_back(options[nodes[row].row]); return true; }
            for (int e = nodes[row].left; e != row; e = nodes[e].left) uncover(nodes[e].col);
        }
        uncover(best);
        return false;
    }
};

using Pencils = std::array<std::vector<Row>, 67>;
bool audit_all(const Available &state, Pencils &receipt, int budget) {
    // Ordinary unaltered witnesses are cheap to confirm. Regenerate a pencil only when
    // the enlarged partial packing has used one of its required pairs.
    for (int p = 1; p <= 66; ++p) {
        Available test = state;
        bool okay = !receipt[p].empty();
        for (const auto &row : receipt[p]) if (!test.insert(row)) { okay = false; break; }
        if (okay) {
            bool complete = !test.adjacent[p];
            if (p >= 14) for (int x = 1; x <= 13; ++x) if (test.adjacent[x] & bit(p)) complete = false;
            if (complete) continue;
        }
        Local local(state, p);
        local.limit = budget;
        local.generate();
        if (!local.solve()) return false;
        receipt[p] = local.result;
    }
    return true;
}

#ifndef PENCIL_LOCAL_LIBRARY
int main(int argc, char **argv) {
    if (argc != 6) return 2;
    std::mt19937_64 rng(std::stoul(argv[1]));
    std::ifstream input(argv[2]);
    int rounds = std::stoi(argv[3]), budget = std::stoi(argv[4]);
    std::string prefix = argv[5];
    std::array<Row, 143> table{};
    Available seed;
    for (int i = 0; i < 143; ++i) {
        for (int &p : table[i]) { input >> p; assert(input && p > 0 && p < 67); }
        if (i < 26) assert(seed.insert(table[i], true));
    }
    std::vector<int> pool(117);
    std::iota(pool.begin(), pool.end(), 26);
    int best = 0;
    for (int round = 0; round < rounds; ++round) {
        std::shuffle(pool.begin(), pool.end(), rng);
        Available state = seed;
        Pencils pencils;
        std::vector<int> selected;
        // Below this threshold a prefix has many local candidates. It is still independently
        // tested before any witness is recorded. If this starting prefix fails, restart.
        for (int i : pool) {
            Available next = state;
            if (selected.size() >= 24) break;
            if (next.insert(table[i])) { selected.push_back(i); state = next; }
        }
        if (!audit_all(state, pencils, budget)) continue;
        for (int i : pool) {
            Available next = state;
            if (!next.insert(table[i])) continue;
            Pencils repaired = pencils;
            if (!audit_all(next, repaired, budget)) continue;
            state = next; pencils = std::move(repaired); selected.push_back(i);
        }
        int score = 26 + int(selected.size());
        if (score <= best) continue;
        best = score;
        std::string base = prefix + '-' + std::to_string(best);
        std::ofstream ids(base + ".ids"), proofs(base + ".pencils");
        for (int i = 1; i <= 26; ++i) ids << i << '\n';
        std::sort(selected.begin(), selected.end());
        for (int i : selected) ids << i + 1 << '\n';
        for (int p = 1; p <= 66; ++p) for (const auto &row : pencils[p]) {
            proofs << p;
            for (int q : row) proofs << ' ' << q;
            proofs << '\n';
        }
        ids.close(); proofs.close();
        if (!ids || !proofs) { std::cerr << "Could not save witness\n"; return 4; }
        std::cout << round << ' ' << score << ' ' << 2145 - 15 * score << '\n' << std::flush;
    }
}

#endif
