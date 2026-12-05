// Coordinate ascent over complete local pencils with a controlled common subpacking.
#define PENCIL_LOCAL_LIBRARY
#include "local.cpp"
#include <map>
#include <set>

int main(int argc, char **argv) {
    if (argc != 7) return 2;
    std::mt19937_64 rng(std::stoul(argv[1]));
    std::ifstream table_in(argv[2]), ids_in(argv[3]), witness_in(argv[4]);
    int sweeps = std::stoi(argv[5]);
    std::string prefix = argv[6];
    std::array<Row, 143> table{};
    for (auto &b : table) for (int &p : b) { table_in >> p; assert(table_in); }
    std::set<int> ids;
    for (int i; ids_in >> i;) ids.insert(i - 1);
    assert(ids.size() >= 26);
    Available common;
    for (int i : ids) assert(common.insert(table[i], i < 26));
    Pencils pencils;
    for (int p; witness_in >> p;) {
        Row b;
        for (int &q : b) witness_in >> q;
        std::sort(b.begin(), b.end());
        pencils[p].push_back(b);
    }
    auto score = [&]() {
        std::map<Row, int> count;
        for (const auto &pencil : pencils) for (const auto &b : pencil) ++count[b];
        int n = int(ids.size()) * 15;
        for (auto [b, votes] : count) n += votes * (votes - 1) / 2;
        return n;
    };
    int best = score();
    std::vector<int> order(66);
    std::iota(order.begin(), order.end(), 1);
    for (int epoch = 0; epoch < sweeps; ++epoch) {
        std::shuffle(order.begin(), order.end(), rng);
        for (int p : order) {
            std::map<Row, int> votes;
            for (int q = 1; q <= 66; ++q) if (q != p) {
                for (const Row &b : pencils[q]) if (std::binary_search(b.begin(), b.end(), p)) ++votes[b];
            }
            int old = 0;
            for (const auto &b : pencils[p]) old += votes[b];
            std::vector<std::pair<double, Row>> priority;
            for (const auto &[b, count] : votes) {
                if (count) priority.emplace_back(count + std::generate_canonical<double, 53>(rng) * (epoch % 4 == 3 ? 3.2 : 1.1), b);
            }
            std::sort(priority.rbegin(), priority.rend());
            std::vector<Row> prefix_rows;
            std::vector<Available> states{common};
            for (const auto &[weight, b] : priority) {
                Available next = states.back();
                if (next.insert(b)) { states.push_back(next); prefix_rows.push_back(b); }
            }
            while (!prefix_rows.empty()) {
                Local search(states.back(), p);
                search.generate();
                search.limit = 6500;
                if (search.solve()) {
                    auto candidate = prefix_rows;
                    int points = 0;
                    for (auto row : search.result) {
                        std::sort(row.begin(), row.end());
                        candidate.push_back(row);
                    }
                    for (const auto &b : candidate) points += votes[b];
                    if (points >= old) pencils[p] = candidate;
                    break;
                }
                states.pop_back();
                prefix_rows.pop_back();
            }
            int current = score();
            if (current <= best) continue;
            best = current;
            std::ofstream out(prefix + ".new");
            for (int x = 1; x <= 66; ++x) for (const auto &b : pencils[x]) {
                out << x;
                for (int y : b) out << ' ' << y;
                out << '\n';
            }
            out.close();
            if (!out || std::rename((prefix + ".new").c_str(), (prefix + ".pencils").c_str())) return 4;
            std::cout << epoch << ' ' << p << ' ' << best << '\n' << std::flush;
        }
    }
}
