#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>

class StackingSearch {
 public:
  StackingSearch(int width, int requested_height)
      : width_(width), target_above_base_(requested_height - width) {}

  bool reaches_target() { return visit(0, true); }
  std::uint64_t nodes() const { return nodes_; }

 private:
  using Mask = std::uint64_t;
  int width_;
  int target_above_base_;
  std::array<int, 61> height_{};
  std::uint64_t nodes_ = 0;

  bool visit(Mask used, bool first) {
    ++nodes_;
    const int floor = *std::min_element(height_.begin(), height_.begin() + width_);
    if (floor >= target_above_base_) return true;

    // Choose the narrowest connected interval at the lowest height, from the left.
    int left = -1;
    int span = width_ + 1;
    for (int i = 0; i < width_;) {
      if (height_[i] != floor) {
        ++i;
        continue;
      }
      int j = i + 1;
      while (j < width_ && height_[j] == floor) ++j;
      if (j - i < span) {
        left = i;
        span = j - i;
      }
      i = j;
    }

    // The full-width square is already present underneath the current skyline.
    const Mask available = ((Mask{1} << width_) - 2) & ~used;
    const int largest = std::min(width_ - 1, span);
    const Mask candidates = available & ((Mask{1} << (largest + 1)) - 1);

    // In every completion the entire lowest row in this interval is a sum
    // of distinct available widths. Retain subset sums up to 63.
    Mask sums = 1;
    for (Mask choices = candidates; choices; choices &= choices - 1) {
      sums |= sums << std::countr_zero(choices);
    }
    if (((sums >> span) & 1) == 0) return false;

    for (int side = largest; side > 0; --side) {
      const Mask flag = Mask{1} << side;
      if ((candidates & flag) == 0) continue;
      if (first && side > width_ / 2) continue;
      const int remaining_span = span - side;
      const Mask remaining = available ^ flag;
      if (((sums >> remaining_span) & 1) == 0) continue;
      if (remaining_span && std::countr_zero(remaining) > remaining_span) continue;

      for (int i = left; i < left + side; ++i) height_[i] += side;
      const bool completed = visit(used | flag, false);
      for (int i = left; i < left + side; ++i) height_[i] -= side;
      if (completed) return true;
    }
    return false;
  }
};

int main(int argc, char** argv) {
  if (argc != 3) {
    std::cerr << "Expected strip width and target number of complete rows\n";
    return 2;
  }
  const int width = std::atoi(argv[1]);
  const int target = std::atoi(argv[2]);
  if (width < 1 || width > 61 || target < 0) return 2;
  StackingSearch search(width, target);
  const bool exists = search.reaches_target();
  std::cout << width << (exists ? " REACHED" : " EXHAUSTED")
            << " target=" << target << " nodes=" << search.nodes() << '\n';
  return 0;
}
