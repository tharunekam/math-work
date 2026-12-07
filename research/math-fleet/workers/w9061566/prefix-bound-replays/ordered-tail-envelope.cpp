// An integer upper bound for the range of a finite two-stamp basis.
// Compile with c++ -O3 -std=c++17. Prescribed 28-point case: 28 328 4.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int maximum_target = 400;
constexpr int maximum_points = 32;
using Counts = std::array<int, maximum_target + 1>;
using Row = std::array<short, maximum_target + 1>;
using Scores = std::array<Row, maximum_points>;

class TailSearch {
  int count, target, fixed_limit;
  std::vector<int> upper, cutoffs;
  std::vector<Scores> prefix_scores;
  std::vector<int> choice, suffix_multiplicity;
  std::vector<std::uint64_t> examined, surviving;
  Counts mixed{}, previous{}, next{};

  void prepare_scores() {
    // Preserve the chosen threshold order in the reference calculation.
    const int original[] = {223,211,229,205,239,199,251,187,175,259,163,271,
                            151,283,139,295,127,307,109,319,97,79,61,43,25};
    for (int old_cutoff : original) {
      const int threshold = (old_cutoff * target + 164) / 328;
      if (threshold > 0 && threshold <= target &&
          std::find(cutoffs.begin(), cutoffs.end(), threshold) == cutoffs.end())
        cutoffs.push_back(threshold);
    }
    prefix_scores.resize(cutoffs.size());
    for (std::size_t k = 0; k < cutoffs.size(); ++k) {
      int threshold = cutoffs[k];
      for (int i = 0; i < count; ++i) {
        for (int v = i; v <= upper[i]; ++v) {
          int score = (threshold <= 2*v && 2*v <= target);
          for (int r = 0; r < i; ++r) {
            int lo = std::max(r, threshold - v);
            int hi = std::min({upper[r], v-(i-r), target-v});
            score += (lo <= hi);
          }
          prefix_scores[k][i][v] = static_cast<short>(score);
        }
      }
    }
  }

  bool covers_bound(int last_unfixed, std::size_t cutoff_index) {
    const int threshold = cutoffs[cutoff_index];
    const int first_fixed = last_unfixed + 1;
    const int first_value = choice[first_fixed];
    const int max_prefix_value = std::min(upper[last_unfixed], first_value - 1);
    const auto& scores = prefix_scores[cutoff_index];
    int suffix_values = 0;
    for (int s = threshold; s <= target; ++s)
      suffix_values += suffix_multiplicity[s] != 0;

    for (int v = 0; v <= max_prefix_value; ++v) {
      int potential = 0;
      for (int r = first_fixed; r < count; ++r) {
        int s = v + choice[r];
        potential += threshold <= s && s <= target && suffix_multiplicity[s] == 0;
      }
      mixed[v] = potential;
    }
    auto row_score = [&](int i, int v) {
      bool diagonal_is_reserved = threshold <= 2*v && 2*v <= target &&
                                  suffix_multiplicity[2*v] != 0;
      return scores[i][v] + mixed[v] - diagonal_is_reserved;
    };
    previous[0] = row_score(0, 0);
    int previous_high = 0;
    for (int i = 1; i <= last_unfixed; ++i) {
      int high = std::min(upper[i], first_value-(first_fixed-i));
      int best_before = -10000;
      for (int v = i; v <= high; ++v) {
        if (v-1 <= previous_high) best_before = std::max(best_before, previous[v-1]);
        next[v] = best_before + row_score(i, v);
      }
      std::copy(next.begin()+i, next.begin()+high+1, previous.begin()+i);
      previous_high = high;
    }
    const int best = *std::max_element(previous.begin()+last_unfixed,
                                       previous.begin()+previous_high+1);
    return suffix_values + best >= target - threshold + 1;
  }

  void visit(int fixed) {
    ++examined[fixed];
    const int i = count - 1 - fixed;
    if (fixed > 0) {
      for (std::size_t k = 0; k < cutoffs.size(); ++k)
        if (!covers_bound(i, k)) return;
    }
    ++surviving[fixed];
    if (fixed == fixed_limit) return;
    const int high = fixed == 0 ? upper[i] : std::min(upper[i], choice[i+1]-1);
    for (int v = i; v <= high; ++v) {
      choice[i] = v;
      for (int r = i; r < count; ++r) ++suffix_multiplicity[v+choice[r]];
      visit(fixed+1);
      for (int r = i; r < count; ++r) --suffix_multiplicity[v+choice[r]];
    }
  }

 public:
  TailSearch(int size, int endpoint, int depth, int upper26, int upper27, int upper28)
      : count(size), target(endpoint), fixed_limit(depth), upper(size,endpoint),
        choice(size), suffix_multiplicity(2*endpoint+1), examined(depth+1), surviving(depth+1) {
    if (size < 2 || size > maximum_points || endpoint < size || endpoint > maximum_target ||
        depth < 1 || depth >= size) throw std::invalid_argument("unsupported dimensions");
    const int envelope[] = {0,1,3,5,9,13,17,21,27,33,41,47,55,65,73,81,93,
                            105,117,129,141,153,165,181,197,213,upper26,upper27,upper28};
    for (int i = 0; i < std::min(size,29); ++i) {
      upper[i] = std::min(endpoint,envelope[i]);
      if (upper[i] < i || (i>0 && upper[i]<upper[i-1]))
        throw std::invalid_argument("inconsistent coordinate bound");
    }
    prepare_scores();
  }

  void run() {
    visit(0);
    for (int depth = 0; depth <= fixed_limit; ++depth)
      std::cout << depth << " " << examined[depth] << " " << surviving[depth] << "\n";
  }
};
}

int main(int argc, char** argv) {
  if (argc < 4 || argc > 7) return 2;
  const int upper26 = argc >= 5 ? std::atoi(argv[4]) : 301;
  const int upper27 = argc >= 6 ? std::atoi(argv[5]) : 328;
  const int upper28 = argc >= 7 ? std::atoi(argv[6]) : std::atoi(argv[2]);
  TailSearch search(std::atoi(argv[1]), std::atoi(argv[2]), std::atoi(argv[3]), upper26, upper27, upper28);
  search.run();
}
