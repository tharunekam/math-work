// Audit ten-row families of actual oriented simplicial boundaries.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>

#ifndef CHECK_ORDER
#define CHECK_ORDER 10
#endif
#ifndef REPORT_COMMON
#define REPORT_COMMON 0
#endif
constexpr int order = CHECK_ORDER;
constexpr unsigned all_rows = (1u << order) - 1;
using Matrix = std::array<std::array<int, order>, order>;

struct Column {
    unsigned simplex, support;
    std::array<int, order> entries;
};

int determinant(Matrix a) {
    int previous = 1;
    for (int pivot = 0; pivot < order-1; ++pivot) {
        int row = pivot;
        while (row < order && a[row][pivot] == 0) ++row;
        if (row == order) return 0;
        std::swap(a[row], a[pivot]);
        const int value = a[pivot][pivot];
        for (int i = pivot+1; i < order; ++i) {
            for (int j = pivot+1; j < order; ++j) {
                const int numerator = a[i][j] * value - a[i][pivot] * a[pivot][j];
                if (numerator % previous) std::abort();
                a[i][j] = numerator / previous;
            }
        }
        previous = value;
    }
    return std::abs(a.back().back());
}

class Audit {
    std::vector<Column> columns;
    std::vector<unsigned> future_once, future_twice;
    std::vector<int> future_high;
    std::array<int, order> selected{};
    std::array<unsigned, order> rows{};
    std::array<std::uint64_t, 32> histogram{};
    std::uint64_t families = 0, sparse_only = 0, exceptions = 0;

    void select(int start, int depth, unsigned once, unsigned twice, int high) {
        if (high + std::min(order-depth, future_high[start]) < 1) return;
        if ((twice | future_twice[start] | (once & future_once[start])) != all_rows) return;
        if (depth == order) {
            if (twice != all_rows) return;
            Matrix matrix{};
            for (int i = 0; i < order; ++i)
                for (int j = 0; j < order; ++j) matrix[i][j] = columns[selected[j]].entries[i];
            const int absolute = determinant(matrix);
            if (absolute >= static_cast<int>(histogram.size())) std::abort();
            ++histogram[absolute];
            if (absolute >= 5 && (!REPORT_COMMON || (absolute % 2 && absolute % 3))) {
                ++exceptions;
                if (REPORT_COMMON || exceptions <= 20) {
                    std::cout << "exception " << absolute << " rows";
                    for (unsigned row : rows) std::cout << ' ' << row;
                    std::cout << " columns";
                    for (int column : selected) std::cout << ' ' << columns[column].simplex;
                    std::cout << '\n';
                }
            }
            return;
        }
        for (int j = start; j + order - depth <= static_cast<int>(columns.size()); ++j) {
            const unsigned support = columns[j].support;
            selected[depth] = j;
            select(j+1, depth+1, once | support, twice | (once & support), high+(std::popcount(support)>=3));
        }
    }

    void inspect() {
        ++families;
        std::set<unsigned> cofaces;
        for (int i=0; i<order; ++i)
            for (int j=0; j<i; ++j)
                if (std::popcount(rows[i]^rows[j])==2) cofaces.insert(rows[i]|rows[j]);
        columns.clear();
        for (unsigned top : cofaces) {
            Column c{top, 0, {}};
            for (int i=0; i<order; ++i) if ((rows[i] & top) == rows[i]) {
                c.support |= 1u << i;
                unsigned missing = top ^ rows[i];
                c.entries[i] = std::popcount(rows[i] & (missing-1)) % 2 ? -1 : 1;
            }
            columns.push_back(c);
        }
        std::sort(columns.begin(), columns.end(), [](const Column& a, const Column& b){
            return std::popcount(a.support) > std::popcount(b.support);
        });
        const int n = columns.size();
        future_once.assign(n+1, 0);
        future_twice.assign(n+1, 0);
        future_high.assign(n+1, 0);
        for (int j=n-1; j>=0; --j) {
            future_once[j] = future_once[j+1] | columns[j].support;
            future_twice[j] = future_twice[j+1] | (future_once[j+1] & columns[j].support);
            future_high[j] = future_high[j+1] + (std::popcount(columns[j].support)>=3);
        }
        if (future_high[0] < 1) ++sparse_only;
        select(0, 0, 0, 0, 0);
    }
public:
    int run() {
        while (std::cin >> rows[0]) {
            for (int i=1; i<order; ++i) if (!(std::cin >> rows[i])) return 2;
            inspect();
        }
        if (!std::cin.eof()) return 2;
        std::cout << "families " << families << " only_degree_two_candidates " << sparse_only << '\n';
        std::cout << "determinant_histogram";
        for (std::uint64_t n : histogram) std::cout << ' ' << n;
        std::cout << "\nexceptions " << exceptions << '\n';
        return 0;
    }
};
int main() { return Audit{}.run(); }
