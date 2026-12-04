#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Index = std::uint16_t;
using Indices = std::vector<Index>;

struct Partition {
    unsigned classes;
    Indices residue;
};

struct Search {
    std::vector<Partition> rows;
    std::ofstream emit;
    std::ifstream replay;
    std::uint64_t nodes = 0;
    std::uint64_t leaves = 0;

    bool cover(const Indices& active, const std::vector<unsigned>& remaining) {
        ++nodes;
        if (active.empty()) return true;
        std::vector<unsigned> peak(rows.size(), 0);
        unsigned total = 0;
        unsigned pivot = 0;
        unsigned largest = 0;
        for (unsigned j : remaining) {
            const Partition& row = rows[j];
            std::vector<Index> counts(row.classes, 0);
            for (Index i : active) {
                unsigned value = ++counts[row.residue[i]];
                peak[j] = std::max(peak[j], value);
            }
            total += peak[j];
            if (peak[j] > largest) {
                pivot = j;
                largest = peak[j];
            }
        }
        const bool leaf = total < active.size();
        if (replay.is_open()) {
            int tag = replay.get();
            if (tag < 0 || (leaf && tag != 0) || (!leaf && tag == 0))
                throw std::runtime_error("incorrect capacity leaf or truncated certificate");
            if (!leaf) {
                pivot = static_cast<unsigned>(tag - 1);
                if (std::find(remaining.begin(),remaining.end(),pivot) == remaining.end())
                    throw std::runtime_error("certificate selects an unavailable prime");
            }
        }
        if (emit.is_open()) emit.put(leaf ? 0 : static_cast<char>(pivot+1));
        if (leaf) {
            ++leaves;
            return false;
        }
        const Partition& row = rows[pivot];
        std::vector<Index> counts(row.classes, 0);
        for (Index i : active) ++counts[row.residue[i]];
        std::vector<unsigned> rest;
        for (unsigned j : remaining) if (j != pivot) rest.push_back(j);
        const unsigned other_capacity = total - peak[pivot];
        for (unsigned residue=0; residue<row.classes; ++residue) {
            if (active.size() - counts[residue] > other_capacity) continue;
            Indices next;
            next.reserve(active.size() - counts[residue]);
            for (Index i : active) if (row.residue[i] != residue) next.push_back(i);
            if (cover(next, rest)) return true;
        }
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc!=3) return 2;
    Search search;
    const std::string mode = argv[1];
    if (mode=="emit") search.emit.open(argv[2],std::ios::binary);
    else if (mode=="replay") search.replay.open(argv[2],std::ios::binary);
    else return 2;
    if (!search.emit.is_open() && !search.replay.is_open()) return 2;
    unsigned n, q;
    if (!(std::cin>>n>>q) || n!=10764 || q!=34) return 2;
    for (unsigned j=0; j<q; ++j) {
        Partition row;
        if (!(std::cin>>row.classes) || !row.classes || row.classes>n) return 2;
        row.residue.resize(n);
        for (Index& i : row.residue)
            if (!(std::cin>>i) || i>=row.classes) return 2;
        search.rows.push_back(std::move(row));
    }
    Indices indices(n);
    std::iota(indices.begin(),indices.end(),0);
    std::vector<unsigned> columns(q);
    std::iota(columns.begin(),columns.end(),0);
    bool result = search.cover(indices,columns);
    if (search.replay.is_open() && search.replay.get()!=EOF)
        throw std::runtime_error("unconsumed certificate");
    std::cout<<"cover="<<result<<" nodes="<<search.nodes<<" leaves="<<search.leaves<<'\n';
    return result ? 1 : 0;
}
