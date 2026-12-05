// Verify the lower bounds on all 30 integer certificate sizes by exhaustive search.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

constexpr std::array<int, 8> primes{7,11,13,17,19,23,29,31};
using Capacities = std::array<int, primes.size()>;

class Search {
    int totalLimit, weightLimit;
    std::vector<Capacities> classes;
    std::array<std::array<int, 31>, primes.size()> masses{};
public:
    std::uint64_t nodes = 0;
    Search(int a, int b, int c, int proposed)
        : totalLimit(proposed - 1), weightLimit((totalLimit - 1) / static_cast<int>(primes.size())) {
        for (int site = 1; site <= 58; ++site) {
            if (site % 2 == a || site % 3 == b || site % 5 == c) continue;
            Capacities residue{};
            for (size_t j = 0; j < primes.size(); ++j) residue[j] = site % primes[j];
            classes.push_back(residue);
        }
    }
    bool findsSmaller(size_t index, int total, const Capacities &caps) {
        ++nodes;
        int capSum = std::accumulate(caps.begin(), caps.end(), 0);
        if (total > capSum) return true;  // Extend with zeros.
        int available = weightLimit * static_cast<int>(classes.size() - index);
        if (std::min(totalLimit, total + available) <= capSum) return false;
        for (int w = 0; w <= std::min(weightLimit, totalLimit - total); ++w) {
            Capacities newCaps = caps;
            for (size_t j = 0; j < primes.size(); ++j) {
                int &mass = masses[j][classes[index][j]];
                mass += w;
                newCaps[j] = std::max(mass, caps[j]);
            }
            if (findsSmaller(index + 1, total + w, newCaps)) return true;
            for (size_t j = 0; j < primes.size(); ++j) masses[j][classes[index][j]] -= w;
        }
        return false;
    }
};

int main() {
    const std::array<int,30> proposed = {
        22,22,15,22,16, 22,15,22,22,16, 13,16,16,13,15,
        15,13,16,16,13, 16,22,22,15,22, 16,22,15,22,22};
    std::uint64_t allNodes = 0;
    for (int i = 0; i < 30; ++i) {
        int a = i / 15, b = (i / 5) % 3, c = i % 5;
        Search proof(a,b,c,proposed[i]);
        if (proof.findsSmaller(0,0,{})) {
            std::cerr << "Smaller certificate found for " << a << ' ' << b << ' ' << c << '\n';
            return 1;
        }
        std::cout << a << ' ' << b << ' ' << c << ' ' << proposed[i] << ' ' << proof.nodes << '\n';
        allNodes += proof.nodes;
    }
    std::cout << "All 30 lower bounds verified exhaustively. Search nodes " << allNodes << '\n';
}
