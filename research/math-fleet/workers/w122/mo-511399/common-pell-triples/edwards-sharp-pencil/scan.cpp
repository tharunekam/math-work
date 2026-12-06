#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Integer = std::uint64_t;
using Wide = unsigned __int128;

Integer integer_root(Wide n) {
    Integer root = static_cast<Integer>(std::sqrt(static_cast<long double>(n)));
    while (Wide(root + 1) * (root + 1) <= n) ++root;
    while (Wide(root) * root > n) --root;
    return root;
}

std::vector<int> smallest_prime_factors(int limit) {
    std::vector<int> table(limit + 1);
    for (int p = 2; p <= limit; ++p) {
        if (table[p]) continue;
        for (int n = p; n <= limit; n += p) if (!table[n]) table[n] = p;
    }
    return table;
}

void append_primes(int n, const std::vector<int> &table, std::vector<int> &primes) {
    while (n > 1) {
        int p = table[n];
        primes.push_back(p);
        while (n % p == 0) n /= p;
    }
}

std::vector<Integer> square_classes(int z, const std::vector<int> &table) {
    std::vector<int> primes;
    for (int n : {z - 1, z, z + 1}) append_primes(n, table, primes);
    std::sort(primes.begin(), primes.end());
    primes.erase(std::unique(primes.begin(), primes.end()), primes.end());
    std::vector<Integer> classes{1};
    for (int p : primes) {
        const auto count = classes.size();
        for (std::size_t j = 0; j < count; ++j) classes.push_back(classes[j] * p);
    }
    return classes;
}

// First positive solution of P² - D Q² = 1 with P <= limit, or zero.
Integer fundamental_trace(Wide discriminant, Integer limit) {
    const Integer root = integer_root(discriminant);
    if (Wide(root) * root == discriminant) return 0;
    Integer m = 0, denominator = 1, coefficient = root;
    Integer p = 1, previous_p = 0, q = 0, previous_q = 1;
    while (true) {
        Wide next_p = Wide(coefficient) * p + previous_p;
        if (next_p > limit) return 0;
        Integer next_q = Wide(coefficient) * q + previous_q;
        previous_p = p;
        previous_q = q;
        p = static_cast<Integer>(next_p);
        q = next_q;
        if (Wide(p) * p == discriminant * q * q + 1) return p;
        m = denominator * coefficient - m;
        denominator = (discriminant - Wide(m) * m) / denominator;
        coefficient = (root + m) / denominator;
    }
}

struct Counts {
    Integer models = 0, classes = 0, units = 0, candidates = 0;
    std::array<Integer, 20> histogram{};
};

std::vector<Integer> positive_inputs(int r, int t, Integer bound,
                                     const std::vector<int> &table, Counts &counts) {
    const Integer b = r * r, a = b - 1, c = a + b * t * t;
    const Integer step = 2 * a * b, limit = step * bound + a + b;
    const Integer designated = (Integer(t) * t - 1) / a;
    std::vector<Integer> hits{designated};
    std::vector<int> primes_a;
    append_primes(a, table, primes_a);
    Integer squarefree_a = 1, residue = a;
    for (int p : primes_a) {
        int exponent = 0;
        while (residue % p == 0) { residue /= p; ++exponent; }
        if (exponent % 2) squarefree_a *= p;
    }
    for (Integer e : square_classes(r * t, table)) {
        ++counts.classes;
        Integer common = std::gcd(e, squarefree_a);
        Wide discriminant = Wide(e / common) * (squarefree_a / common);
        Integer first = fundamental_trace(discriminant, limit);
        if (!first) continue;
        ++counts.units;
        Integer trace = first, previous = 1;
        while (true) {
            if (trace > a + b && (trace - a - b) % step == 0) {
                Integer x = (trace - a - b) / step;
                ++counts.candidates;
                Wide factor = Wide(c) * x + 1;
                if (x != designated && factor % e == 0) {
                    Wide residual = factor / e;
                    Integer y = integer_root(residual);
                    if (Wide(y) * y == residual) hits.push_back(x);
                }
            }
            Wide next = 2 * Wide(first) * trace - previous;
            if (next > limit) break;
            previous = trace;
            trace = static_cast<Integer>(next);
        }
    }
    std::sort(hits.begin(), hits.end());
    hits.erase(std::unique(hits.begin(), hits.end()), hits.end());
    return hits;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    const int lo = std::atoi(argv[1]), hi = std::atoi(argv[2]), top = std::atoi(argv[3]);
    const Integer bound = std::strtoull(argv[4], nullptr, 10);
    if (lo < 2 || hi > 36 || lo > hi || top < 2 || top > 15000 ||
        bound < 1 || bound > 1000000000000ULL) return 2;
    auto table = smallest_prime_factors(std::max(hi * top + 1, hi * hi - 1));
    Counts counts;
    for (int r = lo; r <= hi; ++r) {
        const Integer b = r * r, a = b - 1;
        for (int t = 2; t <= top; ++t) {
            if ((Integer(t) * t - 1) % a) continue;
            ++counts.models;
            auto hits = positive_inputs(r, t, bound, table, counts);
            if (hits.size() >= counts.histogram.size()) return 3;
            ++counts.histogram[hits.size()];
            if (hits.size() >= 2) {
                std::cout << "HIT " << r << ' ' << t << ' ' << a << ' ' << b
                          << ' ' << (a + b * t * t);
                for (Integer x : hits) std::cout << ' ' << x;
                std::cout << '\n';
            }
        }
        std::cout << "DONE " << r << ' ' << counts.models << ' ' << counts.classes
                  << ' ' << counts.units << ' ' << counts.candidates;
        for (int k = 1; k <= 8; ++k) std::cout << ' ' << counts.histogram[k];
        std::cout << std::endl;
    }
}
