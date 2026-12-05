// Every allowed simplex column on eleven fixed rows, including one new vertex.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>

constexpr unsigned order = 11;
constexpr unsigned all_rows = (1u << order) - 1;

int incidence(unsigned row, unsigned chamber) {
    if ((row & chamber) != row || std::popcount(chamber ^ row) != 1) return 0;
    return std::popcount(row & ((chamber ^ row) - 1)) % 2 ? -1 : 1;
}

void classify(const std::array<unsigned, order>& rows) {
    unsigned support = 0;
    for (unsigned row : rows) {
        if (std::popcount(row) != 4) throw std::runtime_error("row grade");
        support |= row;
    }
    std::vector<unsigned> chambers;
    std::vector<std::array<int, order>> columns;
    for (unsigned top = support; top; top = (top-1) & support) {
        if (std::popcount(top) != 5) continue;
        std::array<int, order> col{};
        int degree = 0;
        for (unsigned i=0; i<order; ++i) {
            col[i] = incidence(rows[i],top);
            degree += col[i]!=0;
        }
        if (degree>=2) {
            chambers.push_back(top);
            columns.push_back(col);
        }
    }
    unsigned q=columns.size();
    if (q>14) throw std::runtime_error("table exceeds configured memory limit");
    const unsigned size = 1u << (order+q);
    std::vector<int> state(size);
    state[all_rows]=1;
    for (unsigned selected=1; selected < (1u<<q); ++selected) {
        const unsigned j=std::countr_zero(selected), rest=selected^(1u<<j);
        const int k=std::popcount(selected);
        for (unsigned active=1; active<=all_rows; ++active) {
            if (std::popcount(active)!=k) continue;
            int d=0, sign=1;
            for (unsigned left=active; left; left &= left-1) {
                const unsigned i=std::countr_zero(left);
                const unsigned old=(rest<<order) | (all_rows^(active^(1u<<i)));
                d += sign*columns[j][i]*state[old];
                sign=-sign;
            }
            state[(selected<<order) | (all_rows^active)]=d;
        }
    }
    std::map<int,std::uint64_t> bases;
    for (unsigned mask=0; mask<size; ++mask) {
        if (std::popcount(mask)!=int(order)) continue;
        const int d=std::abs(state[mask]);
        ++bases[d];
        state[mask]=d==1 ? -1 : d;
    }
    // A value of -1 records a unit basis. All other values keep the gcd
    // of all full minors of the available columns (empty gcd is zero).
    for (unsigned step=1; step<size; step<<=1) {
        for (unsigned base=0; base<size; base+=2*step) {
            for (unsigned j=0; j<step; ++j) {
                int from=state[base+j];
                int& to=state[base+step+j];
                if (from==-1 || to==-1) to=-1;
                else if (from!=0 && to!=1) to=std::gcd(from,to);
            }
        }
    }
    std::map<int,std::uint64_t> boards;
    unsigned witness=size;
    for (unsigned mask=0; mask<size; ++mask) {
        ++boards[state[mask]];
        if (state[mask]==1 && (witness==size || std::popcount(mask)<std::popcount(witness))) witness=mask;
    }
    std::cout<<"rows";
    for (auto x:rows) std::cout<<' '<<x;
    std::cout<<"\nnontrivial_chambers";
    for (auto x:chambers) std::cout<<' '<<x;
    std::cout<<"\nabsolute_full_minors";
    for (auto [d,n]:bases) std::cout<<' '<<d<<'='<<n;
    std::cout<<"\ncolumn_subsets_by_index";
    for (auto [d,n]:boards) std::cout<<' '<<d<<'='<<n;
    if (witness!=size) {
        std::cout<<"\nsmallest_primitive_without_unit_chambers";
        const unsigned fresh=1u<<std::bit_width(support);
        for (unsigned i=0; i<order; ++i) if ((witness>>i)&1u) std::cout<<' '<<(rows[i]|fresh);
        for (unsigned j=0; j<q; ++j) if ((witness>>(order+j))&1u) std::cout<<' '<<chambers[j];
    }
    std::cout<<'\n'<<std::flush;
}

int main() {
    std::array<unsigned, order> rows{};
    while (std::cin>>rows[0]) {
        for (unsigned i=1;i<order;++i) if (!(std::cin>>rows[i])) return 2;
        classify(rows);
    }
    return std::cin.eof() ? 0 : 2;
}
