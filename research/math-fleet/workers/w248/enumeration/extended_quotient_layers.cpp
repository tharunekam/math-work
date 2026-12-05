// Enumerate signed-projective matrix states, then reconstruct the two SL lifts.
// Extends W03 commit 277cef904c4ba684cc930a297acf6683f4d8746f to n <= 2048.
// The explicit uint32_t node-index bound below remains in force.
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

// Three fixed-size bitmaps eliminate vector reallocation spikes at the largest layers.
// Iterating set bits in numerical order visits only the current layer's elements.
static bool explore(int n) {
    auto start = std::chrono::steady_clock::now();
    Quotient q(n);
    uint64_t count = q.size();
    if (count > UINT32_MAX) throw std::runtime_error("node ID too wide");
    size_t words = (count+63)/64;
    std::vector<uint64_t> seen(words), current(words), next(words);
    uint32_t identity = q.identity();
    seen[identity/64] = current[identity/64] = uint64_t(1) << (identity%64);
    std::vector<uint64_t> projected, translations, rotated;
    uint64_t layer_size = 1, visited = 0;
    uint32_t tr_rank = q.identity_rank(), st_rank = q.rotation_rank();
    while (layer_size) {
        projected.push_back(layer_size);
        visited += layer_size;
        uint64_t next_size = 0, tr = 0, st = 0;
        auto discover = [&](uint32_t node) {
            uint64_t flag = uint64_t(1) << (node % 64);
            uint64_t &word = seen[node/64];
            if (word & flag) return;
            word |= flag;
            next[node/64] |= flag;
            ++next_size;
        };
        for (size_t wi=0; wi<words; ++wi) {
            uint64_t bits=current[wi];
            if (!bits) continue;
            current[wi]=0;
            while (bits) {
                uint32_t node=uint32_t(64*wi+__builtin_ctzll(bits));
                bits &= bits-1;
                uint32_t rank=node/n, t=node-rank*n;
                tr += rank==tr_rank;
                st += rank==st_rank;
                discover(t+1==uint32_t(n) ? node-(n-1) : node+1);
                discover(t==0 ? node+(n-1) : node-1);
                discover(q.rotation_neighbor(rank,t));
            }
        }
        translations.push_back(tr);
        rotated.push_back(st);
        current.swap(next);
        layer_size=next_size;
    }
    if (visited != count || std::accumulate(translations.begin(),translations.end(),uint64_t(0)) != uint32_t(n)
        || std::accumulate(rotated.begin(),rotated.end(),uint64_t(0)) != uint32_t(n))
        throw std::runtime_error("quotient traversal or translation fibers incomplete");
    std::vector<uint64_t> full(projected.size()+1);
    for (size_t d=0; d<projected.size(); ++d) {
        full[d] += 2*projected[d]-translations[d];
        full[d+1] += rotated[d];
    }
    if (!full.back()) full.pop_back();
    if (std::accumulate(full.begin(),full.end(),uint64_t(0)) != 2*count)
        throw std::runtime_error("reconstructed group order mismatch");
    int first_fall=-1, later_rise=-1;
    for (size_t d=0; d+1<full.size(); ++d) {
        if (full[d+1]<full[d] && first_fall<0) first_fall=int(d);
        if (full[d+1]>full[d] && first_fall>=0) { later_rise=int(d); break; }
    }
    auto vec=[](const std::vector<uint64_t>& v) {
        std::cout<<'[';
        for (size_t i=0;i<v.size();++i) { if (i) std::cout<<','; std::cout<<v[i]; }
        std::cout<<']';
    };
    std::cout<<"{\"n\":"<<n<<",\"size\":"<<2*count<<",\"quotient_size\":"<<count<<",\"layers\":";
    vec(full); std::cout<<",\"quotient_layers\":"; vec(projected);
    std::cout<<",\"translation_counts\":"; vec(translations);
    std::cout<<",\"rotated_translation_counts\":"; vec(rotated);
    std::cout<<",\"violation\":";
    if (later_rise<0) std::cout<<"null"; else std::cout<<'['<<first_fall<<','<<later_rise<<']';
    std::cout<<",\"bitmap_bytes\":"<<24*words<<",\"elapsed_ms\":"
             <<std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-start).count()<<"}"<<std::endl;
    return later_rise>=0;
}
int main(int argc,char** argv) {
    if (argc<2) return 64;
    for (int i=1;i<argc;++i) {
        int n=std::stoi(argv[i]);
        if (n<3 || n>2048) return 64;
        if (explore(n)) return 2;
    }
    return 0;
}
