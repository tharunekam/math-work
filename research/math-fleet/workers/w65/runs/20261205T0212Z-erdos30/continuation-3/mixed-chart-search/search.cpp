// C++17. One deterministic, independently replayable record per trial.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <exception>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using std::array;
using std::vector;
using U64 = std::uint64_t;

struct Random {
    U64 state;
    U64 word() {
        U64 z = (state += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    int pick(int limit) { return static_cast<int>(word() % static_cast<U64>(limit)); }
    void shuffle(vector<int>& xs) {
        for (int i = static_cast<int>(xs.size()); i > 1; --i)
            std::swap(xs[i-1], xs[pick(i)]);
    }
};

struct Charts {
    const int q, period, width, polynomial;
    vector<int> labels;
    explicit Charts(int q_) : q(q_), period(q*q-1), width((q+2)*(q+2)),
                              polynomial(q == 32 ? 0x409 : 0x402b) {
        vector<int> powers(period);
        vector<bool> seen(period+1, false);
        int x = 1;
        for (int& y : powers) {
            if (x <= 0 || x > period || seen[x])
                throw std::runtime_error("field generator cycle is not primitive");
            seen[x] = true;
            y = x;
            x <<= 1;
            if (x > period) x ^= polynomial;
        }
        if (x != 1) throw std::runtime_error("field generator cycle does not close");
        for (int j = 0; j < period; ++j)
            if ((powers[j] ^ powers[(q*j)%period]) == 1) labels.push_back(j);
        if (static_cast<int>(labels.size()) != q) throw std::runtime_error("bad trace line");
    }
};

struct Pool {
    vector<int> xs;
    vector<vector<int>> delta;
    array<vector<int>,4> pieces;
    Pool(const Charts& c, const array<int,4>& units, const array<int,4>& phases) {
        for (int j = 0; j < 4; ++j) {
            int start = j*c.width;
            for (int d : c.labels) {
                int residue = (units[j]*d + phases[j]) % c.period;
                int offset = (residue - start % c.period + c.period) % c.period;
                for (int x = start+offset; x < start+c.width; x += c.period) {
                    pieces[j].push_back(static_cast<int>(xs.size()));
                    xs.push_back(x);
                }
            }
        }
        delta.assign(xs.size(), vector<int>(xs.size()));
        for (int i = 0; i < static_cast<int>(xs.size()); ++i)
            for (int j = 0; j < i; ++j) delta[j][i] = delta[i][j] = std::abs(xs[i]-xs[j]);
    }
};

struct Ruler {
    const Pool& p;
    vector<U64> bits;
    vector<unsigned char> present;
    vector<int> ids;
    U64& attempts;
    Ruler(const Pool& p_, int sites, U64& attempts_) :
          p(p_), bits((sites+63)/64), present(p.xs.size(),0), attempts(attempts_) {}
    void unset(int distance) { bits[distance >> 6] &= ~(U64{1} << (distance & 63)); }
    bool add(int idx) {
        if (present[idx]) return false;
        ++attempts;
        const auto& ds = p.delta[idx];
        for (size_t j = 0; j < ids.size(); ++j) {
            int d = ds[ids[j]];
            U64 mask = U64{1} << (d & 63);
            U64& word = bits[d >> 6];
            if (word & mask) {
                for (size_t k = 0; k < j; ++k) unset(ds[ids[k]]);
                return false;
            }
            word |= mask;
        }
        ids.push_back(idx);
        present[idx] = 1;
        return true;
    }
    void remove_at(int position) {
        int idx = ids[position];
        ids[position] = ids.back();
        ids.pop_back();
        present[idx] = 0;
        for (int old : ids) unset(p.delta[idx][old]);
    }
    void reset(const vector<int>& base) {
        std::fill(bits.begin(), bits.end(), 0);
        std::fill(present.begin(), present.end(), 0);
        ids.clear();
        for (int idx : base) if (!add(idx)) throw std::runtime_error("saved state invalid");
    }
};

template<class T> void json_array(const T& xs) {
    std::cout << '[';
    bool continued = false;
    for (const auto& x : xs) {
        if (continued) std::cout << ',';
        std::cout << x;
        continued = true;
    }
    std::cout << ']';
}

void trial(const Charts& c, U64 seed, U64 index, int sweeps) {
    // Multiplication by an odd constant permutes all 64-bit indices. Each trial is restartable.
    Random rng{seed + 0x5851f42d4c957f2dULL * index};
    array<int,4> units = {1,1,5,5}, phases;
    int layout = static_cast<int>(index % 6);
    for (int i = 0; i < layout; ++i) std::next_permutation(units.begin(), units.end());
    for (auto& ph : phases) ph = rng.pick(c.period);
    Pool pool(c, units, phases);
    U64 attempts = 0;
    Ruler s(pool, 4*c.width, attempts);
    vector<int> order(pool.xs.size()), best, walk;
    std::iota(order.begin(), order.end(), 0);
    // Four dense one-piece seeds and an unbiased seed give independent baselines.
    for (int j = 0; j <= 4; ++j) {
        s.reset({});
        if (j < 4) {
            auto own = pool.pieces[j];
            rng.shuffle(own);
            for (int idx : own) s.add(idx);
        }
        rng.shuffle(order);
        for (int idx : order) s.add(idx);
        if (s.ids.size() > best.size()) best = s.ids;
    }
    walk = best;
    for (int r = 0; r < sweeps; ++r) {
        // Diversification includes occasional full restarts and multi-mark exchanges.
        if (r % 43 == 42) {
            s.reset({});
            if (rng.pick(5) < 4) {
                auto own = pool.pieces[rng.pick(4)];
                rng.shuffle(own);
                for (int idx : own) s.add(idx);
            }
        } else {
            s.reset(r % 5 == 0 ? best : walk);
            int cap = std::max(2, static_cast<int>(s.ids.size())/(r%7 == 0 ? 3 : 8));
            int drop = std::min(static_cast<int>(s.ids.size()), 1+rng.pick(cap));
            for (int k = 0; k < drop; ++k) s.remove_at(rng.pick(static_cast<int>(s.ids.size())));
        }
        rng.shuffle(order);
        for (int idx : order) s.add(idx);
        if (s.ids.size() > best.size()) best = s.ids;
        if (s.ids.size() >= walk.size() || rng.pick(12) == 0) walk = s.ids;
    }
    vector<int> marks;
    for (int idx : best) marks.push_back(pool.xs[idx]);
    std::sort(marks.begin(), marks.end());
    // Recompute every integer difference from scratch before writing the witness.
    vector<bool> checked(4*c.width);
    for (size_t i = 0; i < marks.size(); ++i)
        for (size_t j = 0; j < i; ++j) {
            int d = marks[i]-marks[j];
            if (d <= 0 || checked[d]) throw std::runtime_error("final Sidon replay failed");
            checked[d] = true;
        }
    std::cout << "{\"version\":1,\"q\":" << c.q << ",\"m\":" << c.q+2
              << ",\"period\":" << c.period << ",\"polynomial\":" << c.polynomial
              << ",\"seed\":" << seed << ",\"trial\":" << index
              << ",\"sweeps\":" << sweeps << ",\"add_attempts\":" << attempts
              << ",\"sites_per_window\":" << c.width << ",\"pool_size\":" << pool.xs.size()
              << ",\"units\":";
    json_array(units);
    std::cout << ",\"phases\":";
    json_array(phases);
    std::cout << ",\"count\":" << marks.size() << ",\"marks\":";
    json_array(marks);
    std::cout << "}" << std::endl;
}

U64 number(const char* raw) {
    std::string s(raw); size_t end = 0;
    if (s.empty() || s[0] < '0' || s[0] > '9') throw std::invalid_argument("unsigned integer required");
    U64 parsed = std::stoull(s, &end);
    if (end != s.size()) throw std::invalid_argument("unsigned integer required");
    return parsed;
}
int main(int argc, char** argv) {
    try {
        if (argc > 6) throw std::invalid_argument("usage: search [q [seed [first [count [sweeps]]]]]");
        auto q = argc > 1 ? number(argv[1]) : 32;
        auto seed = argc > 2 ? number(argv[2]) : 650030;
        auto first = argc > 3 ? number(argv[3]) : 0;
        auto count = argc > 4 ? number(argv[4]) : 6;
        auto sweeps = argc > 5 ? number(argv[5]) : 64;
        if ((q != 32 && q != 128) || count == 0 || sweeps > 10000000 ||
            count-1 > std::numeric_limits<U64>::max()-first)
            throw std::invalid_argument("use q=32/128, count>0, valid 64-bit trial interval, 0..10^7 sweeps");
        Charts c(static_cast<int>(q));
        for (U64 k = 0; k < count; ++k) trial(c, seed, first+k, static_cast<int>(sweeps));
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
