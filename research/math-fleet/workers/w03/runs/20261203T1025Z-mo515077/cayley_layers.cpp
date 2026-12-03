// Exact finite exploration only; this is not a Lean proof or checker receipt.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

static uint32_t pack(unsigned a, unsigned b, unsigned c, unsigned d) {
  return a | (b << 8) | (c << 16) | (d << 24);
}

static uint64_t group_order(unsigned n) {
  uint64_t result = uint64_t(n) * n * n;
  unsigned remaining = n;
  for (unsigned p = 2; p <= remaining; ++p) {
    if (remaining % p) continue;
    result = result / (uint64_t(p) * p) * (uint64_t(p) * p - 1);
    do { remaining /= p; } while (remaining % p == 0);
  }
  return result;
}

// Zero is a safe empty-slot sentinel: the zero matrix is not in SL(2,Z/n), n>=2.
class Seen {
  std::vector<uint32_t> slots;
  size_t mask;
 public:
  explicit Seen(uint64_t count) {
    size_t capacity = 1;
    while (capacity < 2 * count) capacity <<= 1;
    slots.resize(capacity, 0);
    mask = capacity - 1;
  }
  bool insert(uint32_t key) {
    if (key == 0) throw std::runtime_error("zero matrix reached");
    uint64_t h = key;
    h = (h ^ (h >> 16)) * 0x7feb352dULL;
    h = (h ^ (h >> 15)) * 0x846ca68bULL;
    h ^= h >> 16;
    size_t i = h & mask;
    while (slots[i] && slots[i] != key) i = (i + 1) & mask;
    if (slots[i] == key) return false;
    slots[i] = key;
    return true;
  }
};

static bool explore(unsigned n) {
  auto start = std::chrono::steady_clock::now();
  const uint64_t expected = group_order(n);
  Seen seen(expected);
  std::vector<uint32_t> queue;
  queue.reserve(expected);
  const uint32_t identity = pack(1, 0, 0, 1);
  seen.insert(identity);
  queue.push_back(identity);
  size_t begin = 0, end = 1;
  std::vector<uint64_t> layers;
  while (begin != end) {
    layers.push_back(end - begin);
    for (size_t i = begin; i < end; ++i) {
      uint32_t v = queue[i];
      unsigned a = v & 255, b = (v >> 8) & 255;
      unsigned c = (v >> 16) & 255, d = v >> 24;
      unsigned na = a ? n - a : 0, nb = b ? n - b : 0;
      unsigned nc = c ? n - c : 0, nd = d ? n - d : 0;
      uint32_t adjacent[] = {
          pack(b, na, d, nc),                 // right S
          pack(nb, a, nd, c),                 // right S^-1
          pack(a, (a+b)%n, c, (c+d)%n),       // right T
          pack(a, (b+n-a)%n, c, (d+n-c)%n)    // right T^-1
      };
      for (uint32_t u : adjacent) if (seen.insert(u)) queue.push_back(u);
    }
    begin = end;
    end = queue.size();
  }
  if (queue.size() != expected) throw std::runtime_error("group-order mismatch");
  int decrease = -1, increase = -1;
  for (size_t d = 0; d + 1 < layers.size(); ++d) {
    if (layers[d+1] < layers[d] && decrease < 0) decrease = int(d);
    if (layers[d+1] > layers[d] && decrease >= 0) { increase = int(d); break; }
  }
  auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(
      std::chrono::steady_clock::now() - start).count();
  std::cout << "{\"n\":" << n << ",\"size\":" << queue.size()
            << ",\"expected_size\":" << expected << ",\"layers\":[";
  for (size_t i = 0; i < layers.size(); ++i) {
    if (i) std::cout << ',';
    std::cout << layers[i];
  }
  std::cout << "],\"violation\":";
  if (increase < 0) std::cout << "null";
  else std::cout << '[' << decrease << ',' << increase << ']';
  std::cout << ",\"elapsed_ms\":" << ms << "}" << std::endl;
  return increase >= 0;
}

int main(int argc, char** argv) {
  if (argc != 3) return 1;
  unsigned first = std::stoul(argv[1]), last = std::stoul(argv[2]);
  if (first < 2 || first > last || last > 256) return 1;
  for (unsigned n = first; n <= last; ++n) if (explore(n)) return 2;
  return 0;
}
