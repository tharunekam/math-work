#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

// Pair a subset of the blank graph. Different unordered pairs of matching
// edges charge disjoint triples, even when the four-vertex sets intersect.
struct Search {
    unsigned blank[18] = {};
    unsigned char weight[18][18][18][18] = {};
    unsigned nodes = 0;
    int best = 0;
    std::vector<std::pair<int,int>> chosen;

    void run(unsigned available, int count) {
        ++nodes;
        best = std::max(best, count);
        if (!available) return;
        int i = std::countr_zero(available);
        unsigned rest = available & (available-1);
        run(rest, count);
        for (unsigned p = rest & blank[i]; p; p &= p-1) {
            int j = std::countr_zero(p);
            int gain = 0;
            for (auto [u,v] : chosen) gain += weight[i][j][u][v];
            chosen.emplace_back(i,j);
            run(rest ^ (1u << j), count+gain);
            chosen.pop_back();
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    int n = std::stoi(argv[1]);
    if (n > 18 || n < 4) return 3;
    std::ifstream roster(argv[2]), rows(argv[3]);
    if (!roster || !rows) return 4;
    std::cout << "id\texceptional\tblank_wedges\tmatching_gain\tcombined_bound\tsearch_nodes\n";
    std::string word, record;
    while (std::getline(roster, word)) {
        if (!std::getline(rows, record)) return 5;
        std::istringstream input(record);
        int id;
        unsigned out[18];
        if (!(input >> id)) return 6;
        for (int i = 0; i < n; ++i)
            if (!(input >> out[i]) || (out[i] >> n) || (out[i] & (1u << i))) return 7;
        Search search;
        for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
            bool forward = out[i] & (1u << j);
            bool reverse = out[j] & (1u << i);
            if (forward && reverse) return 8;
            if (!forward && !reverse) {
                search.blank[i] |= 1u << j;
                search.blank[j] |= 1u << i;
            }
        }
        int at = 0, exceptional = 0, forced = 0;
        int ordinary[18][18][18] = {}, wedge[18][18][18] = {};
        for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) for (int k = j+1; k < n; ++k) {
            int blanks = ((search.blank[i] >> j) & 1u) + ((search.blank[i] >> k) & 1u)
                + ((search.blank[j] >> k) & 1u);
            int edge = word.at(at++) == '1';
            bool fork = ((out[i] >> j) & (out[i] >> k) & 1u)
                || ((out[j] >> i) & (out[j] >> k) & 1u) || ((out[k] >> i) & (out[k] >> j) & 1u);
            if (fork && edge) return 9;
            if (!edge && !fork) ++exceptional;
            ordinary[i][j][k] = edge;
            wedge[i][j][k] = !edge && blanks >= 2;
            forced += wedge[i][j][k];
        }
        if (static_cast<unsigned>(at) != word.size()) return 10;
        for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j)
          for (int k = j+1; k < n; ++k) for (int l = k+1; l < n; ++l) {
            int ordinary_faces = ordinary[i][j][k]+ordinary[i][j][l]+ordinary[i][k][l]+ordinary[j][k][l];
            int forced_faces = wedge[i][j][k]+wedge[i][j][l]+wedge[i][k][l]+wedge[j][k][l];
            unsigned char residual = std::max(0, 2-ordinary_faces-forced_faces);
            for (auto b : {std::array<int,4>{i,j,k,l}, {i,k,j,l}, {i,l,j,k}}) {
                int a = b[0], c = b[1], d = b[2], e = b[3];
                search.weight[a][c][d][e] = search.weight[d][e][a][c] = residual;
            }
        }
        search.run((1u << n)-1, 0);
        if (forced+search.best > exceptional) return 11;
        std::cout << id << '\t' << exceptional << '\t' << forced << '\t' << search.best
                  << '\t' << forced+search.best << '\t' << search.nodes << '\n';
    }
    if (std::getline(rows, record)) return 12;
}
