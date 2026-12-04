// Label the two abstract Steiner triple systems in Z/133 using forced additive configurations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

using Row = std::array<int, 13>;
using Line = std::array<int, 3>;
using Equations = std::vector<Row>;

struct Coloring {
    Row point{};
    std::array<std::uint64_t, 2> equal_pairs{};
};

int residue(int value, int prime) {
    int result = value % prime;
    return result < 0 ? result + prime : result;
}

std::vector<Coloring> projective_solutions(Equations matrix, int prime) {
    Row origin{};
    origin[0] = 1;
    matrix.push_back(origin);
    std::vector<int> pivot, free;
    int rank = 0;
    for (int col = 0; col < 13; ++col) {
        int next = rank;
        while (next < int(matrix.size()) && residue(matrix[next][col], prime) == 0) ++next;
        if (next == int(matrix.size())) {
            free.push_back(col);
            continue;
        }
        std::swap(matrix[rank], matrix[next]);
        int inverse = 1;
        while (residue(matrix[rank][col]*inverse, prime) != 1) ++inverse;
        for (int& coefficient : matrix[rank]) coefficient = residue(coefficient*inverse, prime);
        for (int i = 0; i < int(matrix.size()); ++i) {
            if (i == rank || !matrix[i][col]) continue;
            const int scale = matrix[i][col];
            for (int j = col; j < 13; ++j)
                matrix[i][j] = residue(matrix[i][j] - scale*matrix[rank][j], prime);
        }
        pivot.push_back(col);
        ++rank;
    }
    std::vector<Row> basis;
    for (int col : free) {
        Row vec{};
        vec[col] = 1;
        for (int i = 0; i < rank; ++i) vec[pivot[i]] = residue(-matrix[i][col], prime);
        basis.push_back(vec);
    }
    std::vector<Coloring> result;
    const int dimension = int(basis.size());
    for (int first = 0; first < dimension; ++first) {
        std::uint64_t count = 1;
        for (int j = first+1; j < dimension; ++j) count *= prime;
        for (std::uint64_t code = 0; code < count; ++code) {
            std::uint64_t digits = code;
            Coloring item;
            item.point = basis[first];
            for (int j = first+1; j < dimension && digits; ++j) {
                const int coefficient = digits % prime;
                digits /= prime;
                for (int i = 0; i < 13; ++i) item.point[i] += coefficient*basis[j][i];
            }
            for (int& x : item.point) x %= prime;
            for (int a = 0, bit = 0; a < 13; ++a) {
                for (int b = a+1; b < 13; ++b, ++bit) {
                    if (item.point[a] == item.point[b])
                        item.equal_pairs[bit/64] |= std::uint64_t(1) << (bit%64);
                }
            }
            result.push_back(item);
        }
    }
    return result;
}

bool compatible(const Row& points, const std::array<Line, 26>& lines) {
    // Orient every edge so its displacement is in [1,66]. A second edge of the
    // same displacement has to use exactly the same translated third point.
    int third[67];
    int count[67]{};
    for (const auto& line : lines) {
        for (int j = 0; j < 3; ++j) {
            int a = points[line[j]], b = points[line[(j+1)%3]], c = points[line[(j+2)%3]];
            int difference = b-a;
            if (difference < 0) difference += 133;
            if (difference > 66) {
                difference = 133-difference;
                std::swap(a,b);
            }
            int tip = c-a;
            if (tip < 0) tip += 133;
            if (count[difference]) {
                if (third[difference] != tip || count[difference] == 3) return false;
            } else {
                third[difference] = tip;
            }
            ++count[difference];
        }
    }
    return std::none_of(count+1, count+67, [](int n){ return n == 2; });
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream input(argv[1]);
    std::array<Line, 26> lines;
    std::array<Equations, 273> configs;
    for (auto& line : lines) for (int& x : line) input >> x;
    for (auto& equations : configs) {
        int n;
        if (!(input >> n) || n < 3 || n > 4) return 2;
        equations.resize(n);
        for (auto& row : equations) for (int& x : row) input >> x;
    }
    int crt[7][19];
    for (int i = 0; i < 133; ++i) crt[i%7][i%19] = i;
    std::uint64_t patterns = 0, assignments = 0, hits = 0;
    int a, b, c;
    while (input >> a >> b >> c) {
        Equations equations = configs[a];
        for (int idx : {b,c}) equations.insert(equations.end(), configs[idx].begin(), configs[idx].end());
        auto small = projective_solutions(equations, 7);
        auto large = projective_solutions(equations, 19);
        for (const auto& y : large) for (const auto& z : small) {
            if ((y.equal_pairs[0] & z.equal_pairs[0]) || (y.equal_pairs[1] & z.equal_pairs[1])) continue;
            Row points;
            for (int i = 0; i < 13; ++i) points[i] = crt[z.point[i]][y.point[i]];
            ++assignments;
            if (compatible(points, lines)) {
                ++hits;
                std::cout << "HIT " << patterns << " " << a << " " << b << " " << c;
                for (int x : points) std::cout << " " << x;
                std::cout << '\n';
            }
        }
        ++patterns;
    }
    if (!input.eof()) return 2;
    std::cerr << patterns << " patterns, " << assignments << " injective labelings, " << hits << " hits\n";
}
