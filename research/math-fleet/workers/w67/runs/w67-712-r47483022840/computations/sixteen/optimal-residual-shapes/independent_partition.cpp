#include <algorithm>
#include <bit>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

// Input is the ordinary edge word in lexicographic (i,j,k) order.
int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int n = std::stoi(argv[1]);
    if (n < 3 || n > 18) return 2;
    const unsigned full = (1u << n) - 1;
    const auto choose2 = [](int k) { return k * (k - 1) / 2; };
    std::vector<unsigned char> independent(full + 1);
    std::map<std::pair<int,int>, int> histogram;
    std::string word;
    int families = 0;
    while (std::getline(std::cin, word)) {
        if (word.size() != static_cast<unsigned>(n*(n-1)*(n-2)/6)) return 3;
        unsigned links[18][18] = {};
        int at = 0;
        for (int i = 0; i < n; ++i) {
            for (int j = i+1; j < n; ++j) {
                for (int k = j+1; k < n; ++k) {
                    char mark = word.at(at++);
                    if (mark == '0') continue;
                    if (mark != '1') return 4;
                    links[i][j] |= 1u << k;
                    links[i][k] |= 1u << j;
                    links[j][i] |= 1u << k;
                    links[j][k] |= 1u << i;
                    links[k][i] |= 1u << j;
                    links[k][j] |= 1u << i;
                }
            }
        }
        independent[0] = true;
        int alpha = 0;
        std::vector<unsigned> largest_candidates;
        for (unsigned S = 1; S <= full; ++S) {
            unsigned tail = S & (S-1);
            int v = std::countr_zero(S);
            bool ok = independent[tail];
            for (unsigned p = tail; ok && p; p &= p-1) {
                ok = !(links[v][std::countr_zero(p)] & tail);
            }
            independent[S] = ok;
            if (!ok) continue;
            int count = std::popcount(S);
            alpha = std::max(alpha, count);
            if (3*count >= n) largest_candidates.push_back(S);
        }
        int best_arcs = -1;
        for (unsigned A : largest_candidates) {
            // In a partition maximizing the convex sum of binomials an
            // addable vertex would move into its largest part and improve it.
            unsigned rest = full ^ A;
            bool maximal = true;
            for (unsigned p = rest; p; p &= p-1) {
                if (independent[A | (p & -p)]) { maximal = false; break; }
            }
            // If a singleton part can occur, moving its unique vertex might
            // empty a required part. Retain all candidates in that case.
            if ((!maximal && n > 2*alpha+1) || !rest) continue;
            unsigned root = rest & -rest;
            for (unsigned B = (rest-1) & rest; B; B = (B-1) & rest) {
                unsigned C = rest ^ B;
                if (!(B & root) || !independent[B] || !independent[C]) continue;
                int count = choose2(std::popcount(A)) + choose2(std::popcount(B))
                    + choose2(std::popcount(C)) + 3;
                best_arcs = std::max(best_arcs, count);
            }
        }
        ++histogram[{alpha, best_arcs}];
        ++families;
    }
    std::cout << "vertices " << n << "\nfamilies " << families << "\n";
    for (auto [cell, number] : histogram)
        std::cout << "alpha " << cell.first << " three_part_arcs " << cell.second
                  << " families " << number << "\n";
}
