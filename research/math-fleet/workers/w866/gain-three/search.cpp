// Find integer Sidon rulers of size m in [1,(m-gain)^2] using prime-field phase rows.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

struct Row {
  int q, modulus;
  std::vector<int> base;
};

bool prime(int n) {
  if (n < 2) return false;
  for (int i = 2; i*i <= n; ++i) if (n % i == 0) return false;
  return true;
}

int main(int argc, char** argv) {
  if (argc != 7) {
    std::cerr << "usage: search phase-orders lo hi gain maximum-dilation witness.csv\n";
    return 2;
  }
  const int lo = std::stoi(argv[2]), hi = std::stoi(argv[3]);
  const int gain = std::stoi(argv[4]), limit = std::stoi(argv[5]);
  if (lo <= gain || hi < lo || hi > 10000 || gain < 1 || limit < 1) return 2;
  std::ifstream in(argv[1]);
  std::ofstream output(argv[6]);
  if (!in || !output) return 2;
  std::vector<Row> rows;
  const int depth = 72;
  int q, p, e, h, t, norm, u, v;
  while (in >> q >> p >> e >> h >> t >> norm >> u >> v) {
    if (q < lo || q > hi + depth || q != p || e != 1 || h != 0 || !prime(p)) continue;
    const int mod = q*q - 1, u0 = u, v0 = v;
    Row row{q, mod, {}};
    for (int i = 0; i < mod; ++i) {
      if (u == 1) row.base.push_back(i);
      const int next = (int64_t(t)*v - int64_t(norm)*u) % q;
      u = v;
      v = next < 0 ? next + q : next;
    }
    if (u != u0 || v != v0 || int(row.base.size()) != q) return 3;
    rows.push_back(std::move(row));
  }
  if (!in.eof()) return 2;
  output << "m,q,d,start,width\n";
  std::vector<bool> solved(hi+1);
  int remaining = hi-lo+1;
  for (int d = 1; d <= limit && remaining; ++d) {
    for (const auto& row : rows) {
      const int lower = std::max(lo, row.q-depth), upper = std::min(hi, row.q);
      if (std::all_of(solved.begin()+lower, solved.begin()+upper+1, [](bool s){return s;})) continue;
      if (std::gcd(d,row.modulus) != 1) continue;
      std::vector<int> a;
      a.reserve(2*row.q);
      for (int x : row.base) a.push_back(int64_t(x)*d % row.modulus);
      std::sort(a.begin(),a.end());
      for (int j = 0; j < row.q; ++j) a.push_back(a[j]+row.modulus);
      for (int m = lower; m <= upper; ++m) {
        if (solved[m]) continue;
        int width = row.modulus+1, start = -1;
        for (int j = 0; j < row.q; ++j) {
          const int value = a[j+m-1]-a[j]+1;
          if (value < width) { start = j; width = value; }
        }
        if (width <= (m-gain)*(m-gain)) {
          output << m << ',' << row.q << ',' << d << ',' << start << ',' << width << '\n';
          solved[m] = true;
          --remaining;
        }
      }
    }
    if (d == 1 || d == 37 || d == 300 || d == 3000) {
      output.flush();
      std::cerr << "dilation " << d << ", " << remaining << " uncovered sizes\n";
    }
  }
  if (remaining) {
    std::cerr << "uncovered:";
    for (int m = lo; m <= hi; ++m) if (!solved[m]) std::cerr << ' ' << m;
    std::cerr << '\n';
  }
  std::cout << "certificates " << hi-lo+1-remaining << "/" << hi-lo+1 << '\n';
  return remaining ? 1 : 0;
}
