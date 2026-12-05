// Search for disjoint block orbits under a simultaneous cyclic shift of five 13-sets.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using Block = std::array<int, 6>;
struct Search {
    std::mt19937_64 rng;
    int n, cost = 0, best = 1000, classes = 0;
    int index[66][66]{}, counts[165]{}, internal[165]{};
    bool prefer_partial = false;
    std::vector<Block> rows;
    std::string prefix;
    int random_int(int k) { return int(rng() % k); }
    static int shift(int p, int t) { return p == 65 ? p : 13 * (p / 13) + (p % 13 + t) % 13; }
    Search(int n, unsigned seed, std::string prefix) : rng(seed), n(n), rows(n), prefix(prefix) {
        for (auto &r : index) std::fill(std::begin(r), std::end(r), -1);
        for (int p = 0; p < 66; ++p) for (int q = 0; q < p; ++q) if (index[p][q] < 0) {
            for (int t = 0; t < 13; ++t) {
                int u = shift(p,t), v = shift(q,t);
                index[u][v] = index[v][u] = classes;
            }
            ++classes;
        }
        assert(classes == 165);
    }
    bool legal(int r, int j, int p) {
        if (p == 65) return r == 4 && j == 5;
        if (r == 4 && p / 13 != j) return false;
        if (r < 4 && p / 13 == r / 2) return false;
        for (int z = 0; z < 6; ++z) {
            if (z == j || rows[r][z] < 0) continue;
            if (p == rows[r][z]) return false;
            if (p/13 <= 1 && p/13 == rows[r][z]/13) return false;
        }
        return true;
    }
    void recount() {
        std::fill(std::begin(counts), std::end(counts), 0);
        std::fill(std::begin(internal), std::end(internal), 0);
        cost = 0;
        for (int r=0; r<n; ++r) for (int i=0;i<6;++i) for (int j=0;j<i;++j) {
            int code=index[rows[r][i]][rows[r][j]];
            cost += (prefer_partial ? 9 : 1) * counts[code]++;
            if (prefer_partial && r==n-1) cost -= 8*internal[code]++;
        }
    }
    void reset() {
        for (auto &r : rows) r.fill(-1);
        for (int j = 0; j < 4; ++j) {
            int base = 13 * (j / 2);
            rows[j][0] = base;
            rows[j][1] = base + (j % 2 ? 2 : 1);
            rows[j][2] = base + (j % 2 ? 7 : 4);
        }
        rows[4][5] = 65;
        for (int r = 0; r < n; ++r) for (int j = 0; j < 6; ++j) if (rows[r][j] < 0) {
            int p;
            do { p = random_int(65); } while (!legal(r, j, p));
            rows[r][j] = p;
        }
        recount();
    }
    void put(int r, int pos, int fresh) {
        int old = rows[r][pos];
        for (int j = 0; j < 6; ++j) if (j != pos) {
            int neighbor = rows[r][j];
            int old_code=index[old][neighbor], new_code=index[fresh][neighbor];
            cost -= (prefer_partial ? 9 : 1) * --counts[old_code];
            cost += (prefer_partial ? 9 : 1) * counts[new_code]++;
            if (prefer_partial && r==n-1) {
                cost += 8*--internal[old_code];
                cost -= 8*internal[new_code]++;
            }
        }
        rows[r][pos] = fresh;
    }
    bool conflict(int r, int j) {
        for (int i = 0; i < 6; ++i) if (i != j && counts[index[rows[r][j]][rows[r][i]]] > 1) return true;
        return false;
    }
    void save(int epoch, int iteration) {
        if (cost >= best) return;
        best = cost;
        std::cout << epoch << ' ' << iteration << ' ' << best << '\n' << std::flush;
        std::ofstream file(prefix + ".txt");
        for (auto b : rows) { for (int j = 0; j < 6; ++j) file << (j ? " " : "") << b[j]+1; file << '\n'; }
        file.close(); if (!file) std::exit(4);
    }
    void run(int epochs, int attempts) {
        std::vector<Block> best_rows;
        for (int epoch = 0; epoch < epochs; ++epoch) {
            reset();
            if (epoch && epoch%5) {
                rows = best_rows;
                recount();
            }
            if (cost < best) { save(epoch, 0); best_rows = rows; }
            for (int t = 0; t < attempts; ++t) {
                if (!best) return;
                int r = -1, j = -1;
                for (int tries = 0; tries < 20; ++tries) {
                    r = random_int(n); j = random_int(6);
                    if (r < 4 && j < 3) j += 3;
                    if (r == 4 && j == 5) j = random_int(5);
                    if (conflict(r,j)) break;
                }
                int old = rows[r][j], p;
                if (random_int(5)) {
                    p = old;
                    int least = 10000, ties = 0;
                    for (int x = 0; x < 65; ++x) if (x != old && legal(r,j,x)) {
                        put(r,j,x); int trial = cost; put(r,j,old);
                        if (trial > least) continue;
                        if (trial < least) { least = trial; ties = 0; }
                        if (random_int(++ties) == 0) p=x;
                    }
                } else {
                    do { p=random_int(65); } while (!legal(r,j,p));
                }
                int before=cost;
                put(r,j,p);
                double heat=(prefer_partial ? 8.1 : 1.0)*(0.03+0.75*std::pow(1.0-double(t)/attempts,2));
                if (cost>before && std::generate_canonical<double,53>(rng) >= std::exp((before-cost)/heat)) put(r,j,old);
                if (cost < best) { save(epoch,t); best_rows=rows; }
            }
        }
    }
};
int main(int argc,char **argv) {
    if (argc != 6 && argc != 7) return 2;
    int n=std::stoi(argv[1]); assert(n>=5 && n<=11);
    Search search(n,std::stoul(argv[2]),argv[5]);
    search.prefer_partial = argc==7;
    search.run(std::stoi(argv[3]),std::stoi(argv[4]));
}
