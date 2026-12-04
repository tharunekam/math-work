// c++ -std=c++17 -O2 c13_ternary_words.cpp -o /tmp/c13words && /tmp/c13words
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

using Triple = std::array<int, 3>;
using Pair = std::pair<int, int>;

bool minimal_word(const std::string& word) {
    for (int i = 0; i < 13; ++i) {
        std::string r = word.substr(i) + word.substr(0, i);
        if (r < word) return false;
        std::reverse(r.begin(), r.end());
        if (r < word) return false;
    }
    return true;
}

int main() {
    int total = 0, kept = 0;
    for (int code = 0; code < 1594323; ++code) {  // 3^13
        int n = code;
        std::array<int, 3> counts{};
        std::string word(13, '0');
        for (char& s : word) {
            int a = n % 3;
            ++counts[a];
            s += static_cast<char>(a);
            n /= 3;
        }
        if (!counts[0] || !counts[1] || !counts[2] || !minimal_word(word)) continue;
        ++total;
        std::set<Triple> triple_set;
        std::set<Pair> pairs;
        for (int i = 0; i < 13; ++i) {
            int a = word[i] - '0', b = word[(i+1)%13] - '0', c = word[(i+2)%13] - '0';
            triple_set.insert({std::min(a,c), b, std::max(a,c)});
            pairs.emplace(std::min(a,b), std::max(a,b));
        }
        bool possible = true;
        std::vector<Triple> triples(triple_set.begin(), triple_set.end());
        auto weight = [](Triple t) { return t[0] + t[2] - t[1]; };
        std::sort(triples.begin(), triples.end(), [&](Triple a, Triple b) { return weight(a) < weight(b); });
        std::map<Triple,int> ranks;
        for (Triple t : triples) {
            int rank = 2+t[2];
            for (auto [u,r] : ranks) {
                if (u[0] <= t[0] && u[2] <= t[2] && u[1] >= t[1])
                    rank = std::max(rank, r+1);
            }
            ranks[t] = rank;
            if (rank > 4) possible = false;
        }
        std::map<Pair,int> pair_depth;
        for (Pair e : pairs) {
            int depth = 1;
            for (auto [f,d] : pair_depth) {
                if (f.first <= e.first && f.second <= e.second) depth = std::max(depth, d+1);
            }
            pair_depth[e] = depth;
            if (depth > 3) possible = false;
        }
        if (possible) { std::cout << word << '\n'; ++kept; }
    }
    assert(total == 61278 && kept == 52);
}
