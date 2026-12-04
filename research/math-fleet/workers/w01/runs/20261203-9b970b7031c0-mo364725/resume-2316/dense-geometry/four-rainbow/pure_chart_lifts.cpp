#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
struct Relation {
    Mask parity;
    std::vector<Mask> face_masks;
};

struct Sieve {
    std::vector<Mask> forbidden_units;
    std::vector<Relation> relations;
    std::uint64_t examined = 0, free_of_units = 0;
    std::vector<Mask> survivors;

    void check(Mask support) {
        ++examined;
        for (Mask four : forbidden_units)
            if ((support & four) == four) return;
        ++free_of_units;

        std::array<Mask, 32> basis{};
        unsigned rank = 0;
        for (const auto& relation : relations) {
            Mask row = relation.parity;
            if (!row || (row & ~support)) continue;
            bool feasible = std::any_of(relation.face_masks.begin(), relation.face_masks.end(),
                [support](Mask faces) { return !(faces & ~support); });
            if (!feasible) continue;
            while (row) {
                unsigned first = __builtin_ctz(row);
                if (!basis[first]) {
                    basis[first] = row;
                    ++rank;
                    break;
                }
                row ^= basis[first];
            }
        }
        if (rank + 4 == static_cast<unsigned>(__builtin_popcount(support)))
            survivors.push_back(support);
    }

    void lift(const std::vector<Mask>& fibers, std::size_t next, Mask support) {
        if (next == fibers.size()) {
            check(support);
            return;
        }
        Mask fiber = fibers[next];
        for (Mask subset = fiber; subset; subset = (subset - 1) & fiber)
            lift(fibers, next + 1, support | subset);
    }
};

int main() {
    unsigned type_count, forbidden_count, relation_count, orbit_count;
    Mask fixed, optional;
    if (!(std::cin >> type_count >> fixed >> optional >> forbidden_count >> relation_count >> orbit_count)
        || type_count > 31) return 1;
    Sieve sieve;
    for (unsigned i = 0; i < forbidden_count; ++i) {
        Mask four;
        std::cin >> four;
        sieve.forbidden_units.push_back(four);
    }
    for (unsigned i = 0; i < relation_count; ++i) {
        Relation relation;
        std::size_t n;
        std::cin >> relation.parity >> n;
        relation.face_masks.resize(n);
        for (Mask& mask : relation.face_masks) std::cin >> mask;
        sieve.relations.push_back(relation);
    }
    for (unsigned i = 0; i < orbit_count; ++i) {
        std::size_t n;
        std::cin >> n;
        std::vector<Mask> fibers(n);
        for (Mask& fiber : fibers) std::cin >> fiber;
        for (Mask subset = optional;; subset = (subset - 1) & optional) {
            sieve.lift(fibers, 0, fixed | subset);
            if (!subset) break;
        }
    }
    std::cout << sieve.examined << ' ' << sieve.free_of_units << ' ' << sieve.survivors.size() << '\n';
    for (Mask survivor : sieve.survivors) std::cout << survivor << '\n';
}
