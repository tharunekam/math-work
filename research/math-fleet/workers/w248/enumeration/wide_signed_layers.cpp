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
    uint64_t rotation_neighbor(uint32_t rank, uint32_t t) const {
        const Column &x = columns[rank];
        // Current columns (a,c),(-v+t*a,u+t*c). Right S exchanges them and negates the former first.
        int b = (int(t)*x.a+n-x.v)%n, d = (int(t)*x.c+x.u)%n;
        int code = signed_rank[b*n+d];
        if (!code) throw std::runtime_error("nonprimitive neighbor");
        uint32_t new_rank = uint32_t(std::abs(code)-1);
        const Column &y = columns[new_rank];
        int dot = (y.u*x.a+y.v*x.c)%n;
        int new_t = code>0 && dot ? n-dot : dot;
        return uint64_t(new_rank)*n+new_t;
    }
    // Locate the class of u*I using the same determinant-one column coordinates
    // used by every edge. Decode its four entries to verify the identification.
    uint64_t mixed_scalar(int u) const {
        if (u <= 1 || 2*u >= n || int64_t(u)*u % n != 1)
            throw std::runtime_error("invalid nontrivial mixed scalar class");
        int code = signed_rank[u*n];
        if (!code) throw std::runtime_error("mixed scalar column not primitive");
        uint32_t rank = uint32_t(std::abs(code)-1);
        const Column &col = columns[rank];
        int a = code > 0 ? u : n-u;
        int t = (int(col.v)*col.u)%n;
        int b = residue(-int(col.v)+t*col.a,n);
        int d = residue(int(col.u)+t*col.c,n);
        if (col.a != a || col.c != 0 || b != 0 || d != a)
            throw std::runtime_error("mixed scalar state does not decode to scalar matrix");
        return uint64_t(rank)*n+uint32_t(t);
    }
    uint64_t antidiagonal(int u) const {
        int code=signed_rank[u];
        if (code<=0) throw std::runtime_error("noncanonical negative-unity root");
        uint32_t rank=uint32_t(code-1);
        const Column &col=columns[rank];
        int t=col.u*u%n;
        if (col.a!=0 || col.c!=u || residue(col.a*t-col.v,n)!=u || (col.c*t+col.u)%n!=0)
            throw std::runtime_error("incorrect antidiagonal representative");
        return uint64_t(rank)*n+uint32_t(t);
    }
    void print_entries(uint64_t id) const {
        uint32_t rank=uint32_t(id/n), t=uint32_t(id%uint32_t(n));
        const Column &col=columns[rank];
        std::cout<<'['<<col.a<<','<<residue(int(t)*col.a-col.v,n)<<','<<col.c
                 <<','<<(int(t)*col.c+col.u)%n<<']';
    }
    uint64_t identity() const {
        int rank = identity_rank();
        if (rank<0 || rotation_rank()<0) throw std::runtime_error("noncanonical standard column");
        return uint64_t(rank)*n + columns[rank].v; // second column is (0,1)
    }
};

// Two bitplanes encode unvisited (0,0), processed (0,1), active-even
// (1,0), and active-odd (1,1). The first coordinate is the frontier bit.
// The next layer has the opposite parity tag; a processed cell is never rediscovered.
static bool explore(int n) {
    auto start = std::chrono::steady_clock::now();
    Quotient q(n);
    uint64_t count = q.size();
    size_t words = (count+63)/64;
    std::vector<uint64_t> frontier(words), tag(words);
    uint64_t identity = q.identity();
    frontier[identity/64] = uint64_t(1) << (identity%64);
    bool odd=false;
    std::vector<uint64_t> projected, translations, rotated;
    std::vector<int> scalar_roots, scalar_distance;
    std::vector<uint64_t> scalar_states;
    std::vector<int> negative_roots;
    std::vector<uint64_t> negative_states;
    std::vector<int> negative_depths;
    std::vector<int> translation_depth(n,-1), rotated_depth(n,-1);
    std::vector<std::pair<int,std::vector<uint64_t>>> late_layers;
    auto translated=[&](uint64_t id,bool forward) {
        uint32_t t=uint32_t(id%n);
        if (forward) return t+1==uint32_t(n) ? id-(n-1) : id+1;
        return t==0 ? id+(n-1) : id-1;
    };
    for (int u=1;2*u<n;++u) {
        if ((int64_t(u)*u+1)%n) continue;
        uint64_t id=q.antidiagonal(u);
        negative_roots.push_back(u);
        negative_states.push_back(id);
        negative_states.push_back(q.rotation_neighbor(uint32_t(id/n),uint32_t(id%n)));
        negative_states.push_back(translated(id,true)); negative_states.push_back(translated(id,false));
    }
    negative_depths.resize(negative_states.size(),-1);
    for (int u=2; 2*u<n; ++u) {
        if (int64_t(u)*u % n != 1) continue;
        scalar_roots.push_back(u);
        scalar_states.push_back(q.mixed_scalar(u));
        scalar_distance.push_back(-1);
    }
    uint64_t layer_size = 1, visited = 0;
    uint32_t tr_rank = q.identity_rank(), st_rank = q.rotation_rank();
    while (layer_size) {
        auto active_word=[&](size_t wi){return frontier[wi] & (odd ? tag[wi] : ~tag[wi]);};
        auto active=[&](uint64_t id){return (active_word(id/64) & (uint64_t(1)<<(id%64)))!=0;};
        for (size_t i=0;i<negative_states.size();++i) if (active(negative_states[i])) {
            if (negative_depths[i]>=0) throw std::runtime_error("antidiagonal revisited");
            negative_depths[i]=int(projected.size());
        }
        for (size_t i=0; i<scalar_states.size(); ++i) {
            if (active(scalar_states[i])) {
                if (scalar_distance[i] >= 0) throw std::runtime_error("mixed scalar revisited");
                scalar_distance[i]=int(projected.size());
            }
        }
        projected.push_back(layer_size);
        visited += layer_size;
        uint64_t next_size = 0, tr = 0, st = 0;
        bool retain=visited>count/2 && layer_size<=512;
        if(retain) late_layers.emplace_back(int(projected.size()-1),std::vector<uint64_t>());
        auto discover = [&](uint64_t node) {
            uint64_t flag = uint64_t(1) << (node%64);
            size_t wi=node/64;
            if ((frontier[wi]|tag[wi]) & flag) return;
            frontier[wi]|=flag;
            if (!odd) tag[wi]|=flag;
            ++next_size;
        };
        for (size_t wi=0; wi<words; ++wi) {
            uint64_t bits=active_word(wi);
            if (!bits) continue;
            frontier[wi] &= ~bits;
            tag[wi] |= bits;
            while (bits) {
                uint64_t node=uint64_t(64)*wi+__builtin_ctzll(bits);
                bits &= bits-1;
                uint32_t rank=uint32_t(node/n), t=uint32_t(node-uint64_t(rank)*n);
                if(retain) late_layers.back().second.push_back(node);
                if(rank==tr_rank) translation_depth[t]=int(projected.size()-1);
                if(rank==st_rank) rotated_depth[t]=int(projected.size()-1);
                tr += rank==tr_rank;
                st += rank==st_rank;
                discover(t+1==uint32_t(n) ? node-(n-1) : node+1);
                discover(t==0 ? node+(n-1) : node-1);
                discover(q.rotation_neighbor(rank,t));
            }
        }
        translations.push_back(tr);
        rotated.push_back(st);
        odd=!odd;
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
    std::cout<<",\"mixed_scalars\":[";
    for (size_t i=0;i<scalar_roots.size();++i) {
        if (scalar_distance[i]<0) throw std::runtime_error("mixed scalar not reached");
        if (i) std::cout<<',';
        int u=scalar_roots[i], m=n*n;
        auto bz=bezout(u,m);
        if (bz.gcd != 1) throw std::runtime_error("scalar has no unit lift modulo n squared");
        int tr=residue(u+residue(bz.x,m),m);
        std::cout<<"{\"u\":"<<u<<",\"quotient_distance\":"<<scalar_distance[i]
                 <<",\"trace_residue_mod_n_squared\":"<<tr
                 <<",\"min_absolute_trace\":"<<std::min(tr,m-tr)<<"}";
    }
    std::cout<<"],\"negative_unity_cells\":[";
    for (size_t i=0;i<negative_roots.size();++i) {
        if(i) std::cout<<',';
        std::cout<<"{\"u\":"<<negative_roots[i]<<",\"saddle_rotation_T_Tinv\":[";
        for(int j=0;j<4;++j){if(j)std::cout<<',';if(negative_depths[4*i+j]<0)throw std::runtime_error("missing antidiagonal");std::cout<<negative_depths[4*i+j];}
        std::cout<<"]}";
    }
    std::cout<<"],\"late_projective_matrices\":{";
    for(size_t i=0;i<late_layers.size();++i) {
        if(i)std::cout<<',';
        std::cout<<'\"'<<late_layers[i].first<<"\":[";
        const auto &states=late_layers[i].second;
        for(size_t j=0;j<states.size();++j){if(j)std::cout<<',';q.print_entries(states[j]);}
        std::cout<<']';
    }
    std::cout<<"},\"translation_parameter_distances\":[";
    for (int i=0;i<n;++i){if(i)std::cout<<',';if(translation_depth[i]<0)throw std::runtime_error("missing translation");std::cout<<translation_depth[i];}
    std::cout<<"],\"rotated_parameter_distances\":[";
    for (int i=0;i<n;++i){if(i)std::cout<<',';if(rotated_depth[i]<0)throw std::runtime_error("missing rotated translation");std::cout<<rotated_depth[i];}
    std::cout<<"],\"violation\":";
    if (later_rise<0) std::cout<<"null"; else std::cout<<'['<<first_fall<<','<<later_rise<<']';
    std::cout<<",\"bitmap_bytes\":"<<16*words<<",\"elapsed_ms\":"
             <<std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-start).count()<<"}"<<std::endl;
    return later_rise>=0;
}
int main(int argc,char** argv) {
    if (argc<2) return 64;
    for (int i=1;i<argc;++i) {
        int n=std::stoi(argv[i]);
        if (n<3 || n>3300) return 64;
        if (explore(n)) return 2;
    }
    return 0;
}
