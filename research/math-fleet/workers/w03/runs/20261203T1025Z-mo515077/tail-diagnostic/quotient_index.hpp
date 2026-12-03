// Enumerate signed-projective matrix states, then reconstruct the two SL lifts.
// See ../theory/STRUCTURE.md. This program performs finite exploration.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

struct Bezout { int gcd, x, y; };
static Bezout bezout(int a, int b) {
    if (!b) return {a, 1, 0};
    auto r = bezout(b, a % b);
    return {r.gcd, r.y, r.x - (a / b) * r.y};
}
static int residue(int a, int n) {
    int r = a % n;
    return r < 0 ? r + n : r;
}
static uint64_t group_order(int n) {
    uint64_t size = uint64_t(n) * n * n;
    int rest = n;
    for (int p = 2; p <= rest; ++p) {
        if (rest % p) continue;
        size = size / (p*p) * (p*p-1);
        do { rest /= p; } while (rest % p == 0);
    }
    return size;
}

struct Column { uint16_t a, c, u, v; };
class Quotient {
    int n;
    std::vector<Column> columns;
    // A positive code r+1 denotes a representative; its negative denotes its opposite.
    std::vector<int32_t> signed_rank;
public:
    explicit Quotient(int modulus) : n(modulus), signed_rank(n*n) {
        for (int a = 0; a < n; ++a) {
            for (int c = 0; c < n; ++c) {
                int direct = a*n+c, opposite = residue(-a,n)*n + residue(-c,n);
                if (direct >= opposite) continue;
                auto first = bezout(a,c);
                auto second = bezout(first.gcd,n);
                if (second.gcd != 1) continue;
                int u = residue(first.x*second.x,n), v = residue(first.y*second.x,n);
                if ((u*a+v*c)%n != 1) throw std::runtime_error("invalid determinant section");
                int code = int(columns.size())+1;
                signed_rank[direct] = code;
                signed_rank[opposite] = -code;
                columns.push_back({uint16_t(a),uint16_t(c),uint16_t(u),uint16_t(v)});
            }
        }
        if (2*size() != group_order(n)) throw std::runtime_error("primitive-column count mismatch");
    }
    uint64_t size() const { return uint64_t(columns.size())*n; }
    int identity_rank() const { return signed_rank[n]-1; }
    int rotation_rank() const { return signed_rank[1]-1; }
    uint32_t rotation_neighbor(uint32_t rank, uint32_t t) const {
        const Column &x = columns[rank];
        // Current columns (a,c),(-v+t*a,u+t*c). Right S exchanges them and negates the former first.
        int b = (int(t)*x.a+n-x.v)%n, d = (int(t)*x.c+x.u)%n;
        int code = signed_rank[b*n+d];
        if (!code) throw std::runtime_error("nonprimitive neighbor");
        uint32_t new_rank = uint32_t(std::abs(code)-1);
        const Column &y = columns[new_rank];
        int dot = (y.u*x.a+y.v*x.c)%n;
        int new_t = code>0 && dot ? n-dot : dot;
        return new_rank*n+new_t;
    }
    uint32_t identity() const {
        int rank = identity_rank();
        if (rank<0 || rotation_rank()<0) throw std::runtime_error("noncanonical standard column");
        return uint32_t(rank*n + columns[rank].v); // second column is (0,1)
    }
};

