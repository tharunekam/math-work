#pragma once
#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

using Integer = std::int64_t;

struct Ruzsa {
    int p, generator;
    Integer modulus, multiplier, rotation, inverse;
    std::vector<int> power, logarithm, square_root;
    std::vector<std::pair<Integer, int>> residues;

    static Integer mod_inverse(Integer a, Integer m) {
        Integer old = a, rem = m, x = 1, y = 0;
        while (rem) {
            Integer q = old / rem;
            std::tie(old, rem) = std::make_pair(rem, old - q * rem);
            std::tie(x, y) = std::make_pair(y, x - q * y);
        }
        if (old != 1) throw std::logic_error("nonunit multiplier");
        return (x % m + m) % m;
    }

    Ruzsa(int prime, int gen, Integer scale, Integer phase)
        : p(prime), generator(gen), modulus(Integer(p) * (p-1)), multiplier(scale),
          rotation(phase), inverse(mod_inverse(scale, modulus)), power(p-1),
          logarithm(p, -1), square_root(p, -1) {
        int value = 1;
        for (int i = 0; i < p-1; ++i) {
            power[i] = value;
            logarithm[value] = i;
            Integer crt = i + Integer(p-1) * ((i - value + p) % p);
            Integer residue = (crt * multiplier % modulus - rotation + modulus) % modulus;
            residues.emplace_back(residue, i);
            value = Integer(value) * generator % p;
        }
        for (int n = 1; n < p; ++n) if (logarithm[n] < 0) throw std::logic_error("nonprimitive generator");
        for (int n = 0; n < p; ++n) square_root[Integer(n) * n % p] = n;
        std::sort(residues.begin(), residues.end());
    }

    std::pair<int,int> summands(Integer sum) const {
        Integer z = (sum % modulus + 2 * rotation) % modulus * inverse % modulus;
        int total = z % p;
        int product = power[z % (p-1)];
        int disc = (Integer(total) * total - 4LL * product) % p;
        if (disc < 0) disc += p;
        int root = square_root[disc];
        if (root < 0) return {-1,-1};
        int u = Integer(total + root) * ((p+1)/2) % p;
        int v = (total - u + p) % p;
        return {logarithm[u], logarithm[v]};
    }
};

class SpecialSums {
    std::vector<Integer> slots = std::vector<Integer>(64);
    std::size_t count = 0;
    std::size_t bucket(Integer x) const {
        auto h = static_cast<std::uint64_t>(x) * 11400714819323198485ULL;
        return (h ^ (h >> 33)) & (slots.size()-1);
    }
    void unchecked(Integer x) {
        auto i = bucket(x);
        while (slots[i]) i = (i+1) & (slots.size()-1);
        slots[i] = x+1;
    }
public:
    bool contains(Integer x) const {
        auto i = bucket(x);
        while (slots[i] && slots[i] != x+1) i = (i+1) & (slots.size()-1);
        return slots[i] != 0;
    }
    void insert(Integer x) {
        if (++count * 10 > slots.size() * 7) {
            std::vector<Integer> old = std::move(slots);
            slots.assign(2 * old.size(), 0);
            for (auto v : old) if (v) unchecked(v-1);
        }
        unchecked(x);
    }
};

class OracleRuler {
    struct Conflict { Integer sum; int other; };
    const Ruzsa& field;
    SpecialSums special;
    std::vector<Integer> lift;
    std::vector<std::vector<Conflict>> conflict;

    bool represented(Integer sum) const {
        if (special.contains(sum)) return true;
        auto [i,j] = field.summands(sum);
        return i >= 0 && lift[i] >= 0 && lift[j] >= 0 && lift[i] + lift[j] == sum;
    }
    void record(Integer sum) {
        special.insert(sum);
        auto [i,j] = field.summands(sum);
        if (i < 0) return;
        conflict[i].push_back({sum,j});
        if (i != j) conflict[j].push_back({sum,i});
    }
public:
    std::vector<Integer> marks, exceptions;
    explicit OracleRuler(const Ruzsa& r) : field(r), lift(r.p-1,-1), conflict(r.p-1) {}

    bool add_extra(Integer x) {
        if (represented(2*x)) return false;
        for (auto a : marks) if (represented(a+x)) return false;
        record(2*x);
        for (auto a : marks) record(a+x);
        marks.push_back(x);
        exceptions.push_back(x);
        return true;
    }
    bool add_lift(Integer x, int i) {
        if (lift[i] >= 0) return false;
        for (auto a : exceptions) if (x == a || represented(x+a)) return false;
        for (const auto& c : conflict[i]) {
            Integer y = c.other == i ? x : lift[c.other];
            if (y >= 0 && x+y == c.sum) return false;
        }
        for (auto a : exceptions) record(x+a);
        lift[i] = x;
        marks.push_back(x);
        return true;
    }
};
