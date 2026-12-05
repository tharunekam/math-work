// Independent check via min-plus convolution on subsets of 14 labelled tokens.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using Count = std::int64_t;
constexpr int leaves = 7;
constexpr int all = (1 << leaves) - 1;
constexpr int states = (1 << (2 * leaves));
constexpr int complete = states - 1;
constexpr std::array<int, leaves> sizes{4, 6, 10, 12, 16, 18, 22};

int bit(int mask, int i) { return (mask >> i) & 1; }

Count ternary_leaf(int fixed1, int fixed2, int fixed3) {
    Count value = 1;
    for (int i = 0; i < leaves; ++i)
        value *= sizes[i] - bit(fixed1,i) - bit(fixed2,i) - bit(fixed3,i);
    return value;
}

// A bit in fixed1 means that the first-level anchor for q covers this half.
// The low 7 bits of T are level-two tokens; the high 7 are level-three tokens.
// Each token must be placed at exactly one descendant at its prescribed depth.
struct HalfTable {
    std::vector<Count> pair_value, half_value;
    std::vector<int> deepest_left, children_left;

    explicit HalfTable(int fixed1) : pair_value(states), half_value(states),
                                    deepest_left(states), children_left(states) {
        for (int T = 0; T < states; ++T) {
            int fixed2 = T & all, third = T >> leaves;
            Count best = std::numeric_limits<Count>::max();
            for (int a = third;; a = (a-1) & third) {
                Count u = ternary_leaf(fixed1, fixed2, a) + ternary_leaf(fixed1, fixed2, a ^ third);
                if (u < best) { best = u; deepest_left[T] = a; }
                if (!a) break;
            }
            pair_value[T] = best;
        }
        for (int T = 0; T < states; ++T) {
            Count best = pair_value[T] + pair_value[0];
            children_left[T] = T;
            // Least token can be assigned to the right child by swapping
            // the two subtrees. This enumerates each unordered partition once.
            int others = T & (T-1);
            for (int a = others;; a = (a-1) & others) {
                Count u = pair_value[a] + pair_value[T ^ a];
                if (u < best) { best = u; children_left[T] = a; }
                if (!a) break;
            }
            half_value[T] = best;
        }
    }
};

int main() {
    Count minimum = std::numeric_limits<Count>::max();
    int best_first = 0, best_T = 0;
    // Put q=5's level-one prefix in the first ternary half by symmetry.
    for (int first = 1; first <= all; first += 2) {
        HalfTable left(first), right(all ^ first);
        for (int T = 0; T < states; ++T) {
            Count u = left.half_value[T] + right.half_value[complete ^ T];
            if (u < minimum) { minimum = u; best_first = first; best_T = T; }
        }
    }
    std::array<std::array<int,3>,leaves> chosen{};
    for (int side = 0; side < 2; ++side) {
        int f = side ? all ^ best_first : best_first;
        int T = side ? complete ^ best_T : best_T;
        HalfTable table(f);
        int separate = table.children_left[T];
        for (int i = 0; i < leaves; ++i) if (bit(f,i)) chosen[i][0] = side;
        for (int child = 0; child < 2; ++child) {
            int block = child ? T ^ separate : separate;
            int left = table.deepest_left[block];
            for (int i = 0; i < leaves; ++i) {
                if (bit(block,i)) chosen[i][1] = side * 2 + child;
                if (bit(block,leaves+i)) chosen[i][2] = side * 4 + child*2 + (1-bit(left,i));
            }
        }
    }
    Count witness_sum = 0;
    for (int s = 0; s < 8; ++s) {
        Count term = 1;
        for (int i = 0; i < leaves; ++i) {
            auto [a,b,c] = chosen[i];
            term *= sizes[i] - int(a==s/4) - int(b==s/2) - int(c==s);
        }
        witness_sum += term;
    }
    if (witness_sum != minimum) return 1;
    std::cout << "minimum missed cells " << minimum << "\n";
    for (auto [a,b,c] : chosen) std::cout << a << ',' << b << ',' << c << '\n';
}
