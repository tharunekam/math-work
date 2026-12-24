// Replay all990-preorder.bin against formula.json using unit propagation
// and emit exact reverse-resolution parent chains for all 990 cases.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

constexpr int N = 1925, B = 9538, U = 14, T = B + U;
struct Row { int a[3]{}, size = 0; };
struct Word { int i = 0, w = 0; array<int, U> units{}; };

vector<Row> rows;
array<vector<int>, 2 * N + 2> occur;
array<int, N + 1> vals{}, reasons{};
vector<int> trail;
int top = 0;

void assign_lit(int l, int r) { vals[l / 2] = l; reasons[l / 2] = r; trail.push_back(l); }
void backtrack(int k) { while ((int)trail.size() > k) { vals[trail.back() / 2] = 0; trail.pop_back(); } top = k; }
int propagate() {
    while (top < (int)trail.size()) {
        for (int id : occur[trail[top++] ^ 1]) {
            const auto &r = rows[id];
            int w = 0; bool sat = false;
            for (int j = 0; j < r.size; j++) {
                int l = r.a[j], x = vals[l / 2];
                if (x == l || (!x && w)) { sat = true; break; }
                if (!x) w = l;
            }
            if (sat) continue;
            if (!w) return id;
            assign_lit(w, id);
        }
    }
    return -1;
}

string make_leaf(int id) {
    vector<int> refs{id};
    array<bool, 2 * N + 2> cur{};
    for (int j = 0; j < rows[id].size; j++) cur[rows[id].a[j]] = true;
    for (auto it = trail.rbegin(); it != trail.rend(); ++it) {
        int l = *it;
        if (!cur[l ^ 1]) continue;
        cur[l ^ 1] = false;
        int r = reasons[l / 2];
        refs.push_back(r);
        if (r < B) {
            for (int k = 0; k < rows[r].size; k++) {
                int x = rows[r].a[k];
                if (x != l) cur[x] = true;
            }
        }
    }
    for (bool x : cur) if (x) { cerr << "BUG: residual lit\n"; abort(); }
    ostringstream o;
    o << "{\"parents\":[";
    for (size_t j = 0; j < refs.size(); j++) { if (j) o << ','; o << refs[j]; }
    o << "]}";
    return o.str();
}

// Read ULEB128
const uint8_t *bp, *bend;
int read_u() {
    int val = 0, sh = 0;
    while (bp < bend) {
        uint8_t b = *bp++;
        val |= (b & 0x7f) << sh;
        if (!(b & 0x80)) return val;
        sh += 7;
    }
    abort();
}

int total_leaves = 0;
string replay_node(int depth) {
    int v = read_u();
    if (v == 0) {
        int c = propagate();
        if (c < 0) { cerr << "NO CONFLICT at depth " << depth << "\n"; abort(); }
        total_leaves++;
        return make_leaf(c);
    }
    int k = (int)trail.size();
    // Positive branch: signedUnit v true -> literal 2*v
    assign_lit(2 * v, T + depth);
    int cy = propagate();
    string y = (cy >= 0 && *bp == 0) ? (bp++, total_leaves++, make_leaf(cy)) : replay_node(depth + 1);
    backtrack(k);
    // Negative branch: signedUnit v false -> literal 2*v+1
    assign_lit(2 * v + 1, T + depth);
    int cn = propagate();
    string n = (cn >= 0 && *bp == 0) ? (bp++, total_leaves++, make_leaf(cn)) : replay_node(depth + 1);
    backtrack(k);
    return "[" + to_string(v) + "," + y + "," + n + "]";
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    ifstream bf(argv[2], ios::binary);
    vector<uint8_t> bin((istreambuf_iterator<char>(bf)), {});
    bp = bin.data(); bend = bp + bin.size();

    // Expect simplified text format produced by python loader
    ifstream ff(argv[1]);
    int nraw, ncases;
    ff >> nraw >> ncases;
    rows.resize(nraw);
    for (int i = 0; i < nraw; i++) {
        ff >> rows[i].size;
        for (int j = 0; j < rows[i].size; j++) {
            ff >> rows[i].a[j];
            occur[rows[i].a[j]].push_back(i);
        }
    }
    ofstream out(argv[3]);
    for (int ci = 0; ci < ncases; ci++) {
        Word w; ff >> w.i >> w.w;
        for (int j = 0; j < U; j++) ff >> w.units[j];
        vals.fill(0); reasons.fill(-1); trail.clear(); top = 0;
        for (int j = 0; j < U; j++) {
            if (vals[w.units[j] / 2] != 0) { cerr << "dup unit\n"; abort(); }
            assign_lit(w.units[j], B + j);
        }
        // Enqueue the 4 unit clauses in raw
        for (int i = 0; i < nraw; i++) {
            if (rows[i].size == 1) {
                int l = rows[i].a[0];
                if (vals[l / 2] == 0) assign_lit(l, i);
                else if (vals[l / 2] != l) { break; }
            }
        }
        // Check if initial units already conflict!
        int pre = propagate();
        string tree;
        if (pre >= 0) {
            int v = read_u();
            if (v != 0) { cerr << "expected leaf on unit conflict case " << ci << "\n"; abort(); }
            total_leaves++;
            tree = make_leaf(pre);
        } else {
            tree = replay_node(0);
        }
        out << "{\"case\":" << w.i << ",\"word\":" << w.w << ",\"tree\":" << tree << "}\n";
    }
    if (bp != bend) { cerr << "trailing bytes: " << (bend - bp) << "\n"; return 3; }
    cerr << "SUCCESS: replayed " << ncases << " cases, " << total_leaves << " leaves!\n";
    return 0;
}
