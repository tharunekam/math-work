// Reconstruct the D=2, H=12 Sidon witness from its fixed winning parameters.
// Standard output is the complete canonical D2-H12.json, including its final newline.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {

constexpr int horizon = 12;
constexpr int prime = 4073;
constexpr int generator = 3;
constexpr int modulus = prime * (prime - 1);
constexpr int multiplier = 16486831;
constexpr int rotation = 1164;
constexpr int first_reserve = 1352236;
constexpr int fill_through = 9;
constexpr int max_fill_candidates = 75000;

constexpr int cap(int level) {
    return 2 * (level + 1) * (1 << (2 * level));
}

constexpr std::array<int, 44> seed = {
    0, 1, 3, 7, 12, 20, 30, 44, 65, 80, 96, 122, 147, 181, 203, 251,
    289, 360, 400, 474, 564, 592, 661, 774, 821, 915, 969, 1015,
    1158, 1311, 1394, 1522, 1571, 1820, 1895, 2028, 2253, 2378,
    2509, 2779, 2924, 3154, 3353, 3590
};

class Ruler {
public:
    Ruler() : sums((2 * cap(horizon)) / 64 + 1) {}

    bool add(int x) {
        if (occupied(2 * x)) return false;
        for (int a : marks) {
            if (occupied(a + x)) return false;
        }
        for (int a : marks) record(a + x);
        record(2 * x);
        marks.push_back(x);
        return true;
    }

    std::vector<int> marks;

private:
    std::vector<std::uint64_t> sums;

    bool occupied(int sum) const {
        return (sums[sum / 64] >> (sum % 64)) & 1U;
    }

    void record(int sum) {
        sums[sum / 64] |= std::uint64_t{1} << (sum % 64);
    }
};

std::vector<int> sorted_residues() {
    std::vector<int> residues;
    int power = 1;
    for (int i = 0; i < prime - 1; ++i) {
        const int adjustment = (i - power + prime) % prime;
        const int crt = i + (prime - 1) * adjustment;
        const int scaled = static_cast<int>((std::int64_t{crt} * multiplier) % modulus);
        residues.push_back((scaled - rotation + modulus) % modulus);
        power = (power * generator) % prime;
    }
    std::sort(residues.begin(), residues.end());
    return residues;
}

std::vector<int> reconstruct() {
    Ruler ruler;
    for (int x : seed) {
        if (!ruler.add(x)) throw std::logic_error("collision in fixed seed");
    }
    const std::vector<int> residues = sorted_residues();
    std::vector<bool> taken(residues.size(), false);
    std::size_t residue_index = 0;
    int period_start = 0;
    // Keep the cursor between calls. Every lift is visited in increasing order.
    auto accept_lifts_through = [&](int upper) {
        while (period_start + residues[residue_index] <= upper) {
            const int x = period_start + residues[residue_index];
            if (!taken[residue_index] && ruler.add(x)) taken[residue_index] = true;
            if (++residue_index == residues.size()) {
                residue_index = 0;
                period_start += modulus;
            }
        }
    };
    accept_lifts_through(first_reserve);
    for (int level = 0; level <= horizon; ++level) {
        const int upper = cap(level);
        accept_lifts_through(upper);
        if (level > fill_through) continue;
        const int required = (1 << level) + 1;
        int count = static_cast<int>(std::count_if(ruler.marks.begin(), ruler.marks.end(),
            [upper](int x) { return x <= upper; }));
        const int previous = level == 0 ? 0 : cap(level - 1);
        const int lower = std::max(previous, upper - max_fill_candidates + 1);
        for (int x = upper; x >= lower && count < required; --x) {
            if (ruler.add(x)) ++count;
        }
    }

    std::sort(ruler.marks.begin(), ruler.marks.end());
    if (ruler.marks.size() != 4154) throw std::logic_error("unexpected completed ruler size");
    ruler.marks.resize((1 << horizon) + 1);
    for (int k = 0; k <= horizon; ++k) {
        if (ruler.marks[1 << k] > cap(k)) throw std::logic_error("dyadic cap failed");
    }
    return ruler.marks;
}

} // namespace

int main() {
    const auto marks = reconstruct();
    std::cout << "{\"coefficient\":2,\"horizon\":12,\"marks\":[";
    for (std::size_t i = 0; i < marks.size(); ++i) {
        if (i) std::cout << ',';
        std::cout << marks[i];
    }
    std::cout << "]}\n";
}
