#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
struct Row { Mask sites; int residue; };

class Search {
 public:
  Search(const std::vector<int>& primes, int length, std::array<int, 3> start)
      : primes_(primes), length_(length), start_(start), answer_(primes.size(), 0) {
    if (primes.size() > 31) throw std::invalid_argument("too many moduli");
    const auto count = primes.size() - start.size();
    std::vector<std::vector<Mask>> buckets(count);
    rows_.resize(count);
    for (std::size_t k = 0; k < count; ++k) buckets[k].resize(primes[k + 3]);
    for (int n = 1; n <= length; ++n) {
      if (n % 2 == start[0] || n % 3 == start[1] || n % 5 == start[2]) continue;
      if (sites_.size() == 63) throw std::range_error("more than 63 surviving sites");
      Mask bit = Mask{1} << sites_.size();
      sites_.push_back(n);
      for (std::size_t k = 0; k < count; ++k) buckets[k][n % primes[k + 3]] |= bit;
    }
    for (std::size_t k = 0; k < count; ++k) {
      for (std::size_t r = 0; r < buckets[k].size(); ++r) {
        if (std::popcount(buckets[k][r]) > 1) rows_[k].push_back({buckets[k][r], int(r)});
      }
    }
    std::copy(start.begin(), start.end(), answer_.begin());
  }

  bool run() {
    bool success = visit((Mask{1} << sites_.size()) - 1, (1u << rows_.size()) - 1, 0);
    if (success) {
      for (int n = 1; n <= length_; ++n) {
        bool covered = false;
        for (std::size_t k = 0; k < primes_.size(); ++k) covered |= n % primes_[k] == answer_[k];
        if (!covered) throw std::logic_error("invalid reconstructed cover");
      }
    }
    return success;
  }

  const std::vector<int>& answer() const { return answer_; }
  std::uint64_t nodes = 0;

 private:
  bool visit(Mask left, unsigned active, unsigned singles) {
    ++nodes;
    const int needed = std::popcount(left);
    if (needed <= std::popcount(active | singles)) {
      unsigned free = active | singles;
      while (left) {
        int site = std::countr_zero(left), k = std::countr_zero(free);
        answer_[k + 3] = sites_[site] % primes_[k + 3];
        left &= left - 1;
        free &= free - 1;
      }
      return true;
    }
    int capacity = std::popcount(singles), chosen = -1, most = 0, fewest = 0;
    for (unsigned todo = active; todo; todo &= todo - 1) {
      int k = std::countr_zero(todo), largest = 1, choices = 0;
      for (auto row : rows_[k]) {
        int hits = std::popcount(left & row.sites);
        if (hits > 1) { largest = std::max(largest, hits); ++choices; }
      }
      capacity += largest;
      if (choices == 0) { active ^= 1u << k; singles |= 1u << k; }
      else if (largest > most || (largest == most && choices < fewest)) {
        chosen = k; most = largest; fewest = choices;
      }
    }
    if (capacity < needed) return false;
    if (chosen < 0) throw std::logic_error("terminal capacity inconsistency");
    unsigned bit = 1u << chosen;
    for (auto row : rows_[chosen]) {
      if (std::popcount(left & row.sites) < 2) continue;
      if (visit(left & ~row.sites, active ^ bit, singles)) {
        answer_[chosen + 3] = row.residue;
        return true;
      }
    }
    return visit(left, active ^ bit, singles | bit);
  }

  const std::vector<int>& primes_;
  int length_;
  std::array<int, 3> start_;
  std::vector<int> sites_, answer_;
  std::vector<std::vector<Row>> rows_;
};

int main(int argc, char** argv) {
  if (argc != 4) throw std::invalid_argument("usage: reserve_search cutoff length first|all");
  const int bound = std::stoi(argv[1]), length = std::stoi(argv[2]);
  if (bound < 5 || length < 0) throw std::invalid_argument("requires cutoff >= 5 and length >= 0");
  std::vector<int> primes;
  for (int p = 2; p <= bound; ++p) {
    bool prime = true;
    for (int q = 2; q <= p / q; ++q) if (p % q == 0) { prime = false; break; }
    if (prime) primes.push_back(p);
  }
  const std::string mode = argv[3];
  if (mode != "first" && mode != "all") throw std::invalid_argument("unrecognized search mode");
  for (int a = 0; a < 2; ++a) for (int b = 0; b < 3; ++b) for (int c = 0; c < 5; ++c) {
    Search search(primes, length, {a, b, c});
    bool cover = search.run();
    std::cout << a << ' ' << b << ' ' << c << ' ' << search.nodes;
    if (cover) for (int r : search.answer()) std::cout << ' ' << r;
    std::cout << '\n';
    if (cover && mode == "first") return 0;
  }
}
