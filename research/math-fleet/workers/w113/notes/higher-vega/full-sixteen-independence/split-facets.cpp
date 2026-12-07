// Intersect a 15-dimensional affine weight polytope with one homogeneous cut.
// The input rows describe all current constraints, including redundant ones.
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>

constexpr int dimension = 16;
using Int = std::int64_t;
using Vector = std::array<Int, dimension>;
using Mask = std::uint64_t;
constexpr Int prime = 2147483647;

Int dot(const Vector& a, const Vector& b) {
    __int128 value = 0;
    for (int h = 0; h < dimension; ++h) value += __int128(a[h]) * b[h];
    assert(value >= INT64_MIN && value <= INT64_MAX);
    return Int(value);
}

bool edgeRank(Mask shared, const std::vector<Vector>& rows) {
    std::array<Vector, dimension> echelon{};
    int rank = 0;
    while (shared) {
        int index = std::countr_zero(shared);
        shared &= shared - 1;
        Vector v = rows[index];
        for (Int& x : v) x = (x % prime + prime) % prime;
        for (int j = 0; j < dimension; ++j) {
            if (v[j] == 0) continue;
            if (!echelon[j][j]) {
                echelon[j] = v;
                if (++rank == dimension - 2) return true;
                break;
            }
            const Int pivot = v[j];
            for (int k = j; k < dimension; ++k) {
                v[k] = ((echelon[j][j]*v[k] - pivot*echelon[j][k]) % prime + prime) % prime;
            }
        }
    }
    return false;
}

int main(int argc, char** argv) {
    assert(argc == 5);
    std::ifstream source(argv[1]), inequalities(argv[2]);
    int count, cols, rowsCount;
    source >> count >> cols;
    inequalities >> rowsCount;
    assert(source && inequalities && cols == dimension && count >= 2 && rowsCount < 64);
    Vector graph, cut;
    for (auto& x : graph) source >> x;
    std::vector<Vector> rows(rowsCount);
    for (auto& row : rows) for (auto& x : row) inequalities >> x;
    for (auto& x : cut) inequalities >> x;
    assert(inequalities);
    std::vector<Vector> vertices(count);
    std::vector<Mask> incident(count);
    std::vector<Int> height(count);
    std::array<std::set<Vector>, 2> children;
    std::vector<int> pos, neg;
    for (int i = 0; i < count; ++i) {
        for (Int& x : vertices[i]) source >> x;
        assert(source && std::accumulate(vertices[i].begin(),vertices[i].end(),Int(0)) > 0);
        for (int j = 0; j < rowsCount; ++j) {
            Int v = dot(vertices[i],rows[j]);
            assert(v >= 0);
            if (!v) incident[i] |= Mask(1) << j;
        }
        height[i] = dot(vertices[i],cut);
        if (height[i] >= 0) children[0].insert(vertices[i]);
        if (height[i] <= 0) children[1].insert(vertices[i]);
        if (height[i] > 0) pos.push_back(i);
        if (height[i] < 0) neg.push_back(i);
    }
    assert(!pos.empty() && !neg.empty());
    std::unordered_map<Mask,bool> edges;
    for (int i : pos) for (int j : neg) {
        Mask shared = incident[i] & incident[j];
        if (std::popcount(shared) < dimension-2) continue;
        auto [it, fresh] = edges.try_emplace(shared,false);
        if (fresh) {
            // A rank-14 system in R^16 containing both rays cuts out an edge.
            it->second = edgeRank(shared,rows);
            if (!it->second) {
                // A modular rank can drop. Counting vertices of the minimal
                // common face gives an independent, exact decision in that case.
                int onFace = 0;
                for (Mask m : incident) if ((m & shared) == shared && ++onFace > 2) break;
                it->second = onFace == 2;
            }
        }
        if (!it->second) continue;
        Vector crossing;
        Int divisor = 0;
        for (int h = 0; h < dimension; ++h) {
            __int128 value = __int128(height[i])*vertices[j][h] - __int128(height[j])*vertices[i][h];
            assert(value >= 0 && value <= INT64_MAX);
            crossing[h] = Int(value);
            divisor = std::gcd(divisor, crossing[h]);
        }
        assert(divisor > 0);
        for (Int& x : crossing) x /= divisor;
        children[0].insert(crossing);
        children[1].insert(crossing);
    }
    for (int side = 0; side < 2; ++side) {
        std::ofstream file(argv[3+side]);
        file << children[side].size() << " " << dimension << "\n";
        auto emit = [&](const Vector& v) {
            for (int h=0; h<dimension; ++h) file << (h ? " " : "") << v[h];
            file << "\n";
        };
        emit(graph);
        for (const Vector& v : children[side]) emit(v);
        assert(file);
    }
}
