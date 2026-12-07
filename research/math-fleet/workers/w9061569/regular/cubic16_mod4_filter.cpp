// Read 16-vertex cubic leaves in graph6 format and print the leaves that
// pass the necessary mod-4 square-root test. The accompanying Python driver
// checks the input census and tests the survivors for actual lifts.

#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <iostream>
#include <string>
#include <vector>

namespace {

constexpr int vertex_count = 16;
constexpr int pair_count = vertex_count * (vertex_count - 1) / 2;
constexpr int coordinate_count = pair_count + vertex_count;

using BinaryVector = std::bitset<coordinate_count>;
using BinaryMatrix = std::array<unsigned, vertex_count>;

// graph6 stores pairs by increasing larger endpoint, then smaller endpoint.
// The diagonal is fixed to zero and has no variable of its own.
int pair_index(int first, int second) {
    const int high = std::max(first, second);
    const int low = std::min(first, second);
    return high * (high - 1) / 2 + low;
}

bool has_entry(const BinaryMatrix& matrix, int row, int column) {
    return (matrix[row] & (1U << column)) != 0;
}

struct BinarySpan {
    // Each stored row has its highest set bit at its own array index.
    std::array<BinaryVector, coordinate_count> pivot_rows{};

    BinaryVector reduce(BinaryVector value) const {
        for (int pivot = coordinate_count - 1; pivot >= 0; --pivot) {
            if (value[pivot] && pivot_rows[pivot].any()) {
                value ^= pivot_rows[pivot];
            }
        }
        return value;
    }

    void add(BinaryVector value) {
        value = reduce(value);
        for (int pivot = coordinate_count - 1; pivot >= 0; --pivot) {
            if (value[pivot]) {
                pivot_rows[pivot] = value;
                return;
            }
        }
    }
};

BinaryMatrix decode_graph6(const std::string& code) {
    BinaryMatrix leave{};
    for (int high = 1; high < vertex_count; ++high) {
        for (int low = 0; low < high; ++low) {
            const int index = pair_index(low, high);
            const unsigned packed = static_cast<unsigned>(code[1 + index / 6] - 63);
            const unsigned edge_bit = 1U << (5 - index % 6);
            if ((packed & edge_bit) != 0) {
                leave[low] |= 1U << high;
                leave[high] |= 1U << low;
            }
        }
    }
    return leave;
}

std::vector<BinaryMatrix> root_space_basis(const BinaryMatrix& leave) {
    BinarySpan equations;

    // Each row of a possible parity matrix R has even weight.
    for (int row = 0; row < vertex_count; ++row) {
        BinaryVector even_row;
        for (int column = 0; column < vertex_count; ++column) {
            if (row != column) {
                even_row.set(pair_index(row, column));
            }
        }
        equations.add(even_row);
    }

    // Expand (R L)_{ij} + (L R)_{ij} = 0 over F2. A diagonal entry of R
    // contributes zero. A variable appearing in both products cancels.
    for (int high = 1; high < vertex_count; ++high) {
        for (int low = 0; low < high; ++low) {
            BinaryVector commutation;
            for (int neighbor = 0; neighbor < vertex_count; ++neighbor) {
                if (neighbor != low && has_entry(leave, high, neighbor)) {
                    commutation.flip(pair_index(low, neighbor));
                }
                if (neighbor != high && has_entry(leave, low, neighbor)) {
                    commutation.flip(pair_index(high, neighbor));
                }
            }
            equations.add(commutation);
        }
    }

    // Set one free variable to one at a time. Ascending substitution works
    // because every pivot row depends only on coordinates below its pivot.
    std::vector<BinaryMatrix> basis;
    for (int free_variable = 0; free_variable < pair_count; ++free_variable) {
        if (equations.pivot_rows[free_variable].any()) {
            continue;
        }
        BinaryVector entries;
        entries.set(free_variable);
        for (int pivot = 0; pivot < pair_count; ++pivot) {
            if ((equations.pivot_rows[pivot] & entries).count() % 2 == 1) {
                entries.set(pivot);
            }
        }
        BinaryMatrix matrix{};
        for (int high = 1; high < vertex_count; ++high) {
            for (int low = 0; low < high; ++low) {
                if (entries[pair_index(low, high)]) {
                    matrix[low] |= 1U << high;
                    matrix[high] |= 1U << low;
                }
            }
        }
        basis.push_back(matrix);
    }
    return basis;
}

BinaryVector quadratic_values(const BinaryMatrix& root) {
    BinaryVector values;
    for (int high = 0; high < vertex_count; ++high) {
        // The second binary digit of the row weight is binomial(weight, 2)
        // modulo 2. It must vanish for a diagonal square equal to 4 mod 4.
        const int weight = std::popcount(root[high]);
        values.set(pair_count + high, (weight / 2) % 2 == 1);
        for (int low = 0; low < high; ++low) {
            const int common = std::popcount(root[low] & root[high]);
            values.set(pair_index(low, high), common % 2 == 1);
        }
    }
    return values;
}

struct Result {
    bool passes_mod2;
    bool passes_mod4;
};

Result test_leave(const BinaryMatrix& leave) {
    BinaryVector pairs_only;
    BinaryVector target;
    for (int high = 1; high < vertex_count; ++high) {
        for (int low = 0; low < high; ++low) {
            const int index = pair_index(low, high);
            pairs_only.set(index);
            target.set(index, !has_entry(leave, low, high));
        }
    }

    // A quadratic map on a binary space takes values in the span of its
    // evaluations on basis vectors and sums of two distinct basis vectors.
    BinarySpan mod2_span;
    BinarySpan mod4_span;
    auto add_evaluation = [&](const BinaryMatrix& root) {
        const BinaryVector value = quadratic_values(root);
        mod2_span.add(value & pairs_only);
        mod4_span.add(value);
    };

    const std::vector<BinaryMatrix> basis = root_space_basis(leave);
    for (std::size_t current = 0; current < basis.size(); ++current) {
        add_evaluation(basis[current]);
        for (std::size_t previous = 0; previous < current; ++previous) {
            BinaryMatrix sum{};
            for (int row = 0; row < vertex_count; ++row) {
                sum[row] = basis[current][row] ^ basis[previous][row];
            }
            add_evaluation(sum);
        }
    }
    return {mod2_span.reduce(target).none(), mod4_span.reduce(target).none()};
}

} // namespace

int main() {
    constexpr std::size_t code_length = 1 + (pair_count + 5) / 6;
    const char graph6_order = static_cast<char>(63 + vertex_count);
    int tested = 0;
    int mod2_survivors = 0;
    int mod4_survivors = 0;
    std::string code;

    while (std::cin >> code) {
        if (code.size() != code_length || code[0] != graph6_order) {
            return 1;
        }
        const Result result = test_leave(decode_graph6(code));
        ++tested;
        if (result.passes_mod2) {
            ++mod2_survivors;
        }
        if (result.passes_mod4) {
            ++mod4_survivors;
            std::cout << code << '\n';
        }
    }

    std::cerr << "tested " << tested
              << ", mod2 span passes " << mod2_survivors
              << ", mod4 span passes " << mod4_survivors << '\n';
}
