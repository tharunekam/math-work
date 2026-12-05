// Deterministic coordinate ascent for the single-fresh-prime reduction of Erdos 7.
// Usage: r1_period_search period firstSeed restarts sweeps sampledResidues
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

struct Search {
    int period;
    std::vector<int> divisors, residues, best;
    std::vector<uint16_t> counts;
    std::mt19937 rng;
    int holes, bestHoles;
    int bestSeed = 0, bestSweep = 0;

    explicit Search(int m) : period(m), counts(m), holes(m), bestHoles(m + 1) {
        for (int d = 2; d <= m; ++d)
            if (m % d == 0) divisors.push_back(d);
        residues.resize(divisors.size());
    }
    int draw(int n) { return static_cast<int>(rng() % static_cast<unsigned>(n)); }

    void update(int d, int r, bool insert) {
        for (int z = r; z < period; z += d) {
            if (insert) holes -= counts[z]++ == 0;
            else holes += --counts[z] == 0;
        }
    }
    int gain(int d, int r) const {
        int score = 0;
        for (int z = r; z < period; z += d) score += counts[z] == 0;
        return score;
    }
    void optimize(int i, int sampleSize) {
        int d = divisors[i], incumbent = residues[i];
        update(d, incumbent, false);
        int winner = incumbent, maxGain = gain(d, incumbent), tied = 1;
        for (int j = 0; j < std::min(d, sampleSize); ++j) {
            int candidate = j;
            if (d > sampleSize) {
                int z = draw(period);
                for (int k = 0; k < 31 && counts[z] != 0; ++k) z = draw(period);
                candidate = z % d;
            }
            if (candidate == incumbent) continue;
            int score = gain(d, candidate);
            if (score > maxGain) {
                winner = candidate;
                maxGain = score;
                tied = 1;
            } else if (score == maxGain && draw(++tied) == 0) winner = candidate;
        }
        residues[i] = winner;
        update(d, winner, true);
    }
    void remember(int seed, int sweep) {
        if (holes < bestHoles) {
            bestHoles = holes;
            best = residues;
            bestSeed = seed;
            bestSweep = sweep;
        }
    }
    void run(int seed, int sweeps, int sampleSize) {
        rng.seed(seed);
        std::fill(counts.begin(), counts.end(), 0);
        holes = period;
        std::vector<int> order(divisors.size());
        std::iota(order.begin(), order.end(), 0);
        for (int i : order) {
            residues[i] = draw(divisors[i]);
            update(divisors[i], residues[i], true);
        }
        remember(seed, 0);
        for (int sweep = 1; sweep <= sweeps; ++sweep) {
            for (int j = static_cast<int>(order.size()) - 1; j > 0; --j)
                std::swap(order[j], order[draw(j + 1)]);
            for (int i : order) optimize(i, sampleSize);
            remember(seed, sweep);
        }
    }
};
int main(int argc, char** argv) {
    if (argc != 6) return 2;
    int m = std::stoi(argv[1]), seed = std::stoi(argv[2]), repeats = std::stoi(argv[3]);
    int sweeps = std::stoi(argv[4]), cap = std::stoi(argv[5]);
    if (m < 3 || m > 12000000 || m % 2 == 0 || repeats < 1 || sweeps < 1 || cap < 1) return 2;
    Search s(m);
    for (int j = 0; j < repeats; ++j) s.run(seed+j, sweeps, cap);
    std::cout << "{\"period\":" << m << ",\"first_seed\":" << seed << ",\"restarts\":"
              << repeats << ",\"sweeps\":" << sweeps << ",\"sample_cap\":" << cap
              << ",\"best_seed\":" << s.bestSeed << ",\"best_sweep\":" << s.bestSweep
              << ",\"incremental_holes\":" << s.bestHoles << ",\"residues\":[";
    for (size_t i=0; i<s.best.size(); ++i) std::cout << (i ? "," : "") << s.best[i];
    std::cout << "]}\n";
}
