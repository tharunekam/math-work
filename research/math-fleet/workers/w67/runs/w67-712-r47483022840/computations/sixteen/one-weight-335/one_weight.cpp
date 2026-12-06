// Check a one-parameter continuum of weights for every arc orientation of a fixed ordinary template.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <fstream>
#include <set>
#include <string>
#include <vector>

using Mask = std::uint32_t;
using Wide = __int128_t;
constexpr int capacity = 16;
using Rows = std::array<Mask, capacity>;

struct Cubic {
    // 5*s^3 + b*s^2 + c*s + d
    long long b, c, d;
    long long at(long long x) const { return ((5*x + b)*x + c)*x + d; }

    // Each interval is [k,k+1]; the last interval is [k,infinity).
    bool positive_away_from_zero(int k, bool tail) const {
        if (at(k) < 0 || (k>0 && at(k)==0) || (!tail && at(k+1) <= 0)) return false;
        const Wide disc = Wide(b)*b - 15*c;
        if (disc <= 0) return true;
        const Wide lo = 15*k + b;
        if (lo >= 0 && disc <= lo*lo) return true;
        if (!tail) {
            const Wide hi = 15*(k+1) + b;
            if (hi <= 0 || disc >= hi*hi) return true;
        }
        const Wide h = 2*Wide(b)*b*b - 45*Wide(b)*c + 675*d;
        return h >= 0 && h*h > 4*disc*disc*disc;
    }
};

using Leaf = std::array<long long,5>;
static std::set<Leaf> leaves;

struct Census {
    int n, special = 0, interval = 0, edges = 0;
    Mask full;
    std::array<Rows,capacity> ordinary{}, compatible{};
    std::array<int,capacity> degree{};
    std::array<std::vector<Mask>,capacity> choices;
    unsigned long long nodes = 0, refined = 0, terminal = 0;
    Cubic failure{};
    Rows witness{};

    static int first(Mask m) { return std::countr_zero(m); }
    void maximal(int i, Mask fixed, Mask possible, Mask excluded) {
        if (!possible) {
            if (!excluded) choices[i].push_back(fixed);
            return;
        }
        const int pivot = first(possible | excluded);
        for (Mask m = possible & ~compatible[i][pivot]; m; m &= m-1) {
            const Mask bit = m & -m;
            const int v = first(bit);
            maximal(i, fixed|bit, possible & compatible[i][v], excluded & compatible[i][v]);
            possible ^= bit;
            excluded |= bit;
        }
    }

    Census(int order, const std::string &word): n(order), full((Mask(1)<<n)-1) {
        std::size_t p = 0;
        for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) for (int k=j+1; k<n; ++k) {
            const char b = word.at(p++);
            if (b == '0') continue;
            if (b != '1') throw std::runtime_error("invalid ordinary edge indicator");
            ++edges; ++degree[i]; ++degree[j]; ++degree[k];
            ordinary[i][j] |= Mask(1)<<k; ordinary[j][i] |= Mask(1)<<k;
            ordinary[i][k] |= Mask(1)<<j; ordinary[k][i] |= Mask(1)<<j;
            ordinary[j][k] |= Mask(1)<<i; ordinary[k][j] |= Mask(1)<<i;
        }
        if (p != word.size()) throw std::runtime_error("incorrect word length");
        for (int i=0; i<n; ++i) {
            for (int j=0; j<n; ++j) if (j!=i)
                compatible[i][j] = full & ~((Mask(1)<<i) | (Mask(1)<<j) | ordinary[i][j]);
            maximal(i,0,full & ~(Mask(1)<<i),0);
        }
        for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j)
            for (int k=j+1; k<n; ++k) if (ordinary[i][j] & (Mask(1)<<k))
                if (ordinary[i][j] & ordinary[i][k] & ordinary[j][k])
                    throw std::runtime_error("forbidden ordinary tetrahedron");
    }

    int weight(int source, Mask row) const {
        if (source == special) return 2*std::popcount(row);
        const Mask v = Mask(1)<<special;
        return 2*std::popcount(row & ~v) + ((row & v) ? 2*interval+1 : 0);
    }
    Mask best(int source, Mask allowed) const {
        Mask result = 0;
        int value = 0;
        for (Mask option: choices[source]) {
            const Mask row = option & allowed;
            const int w = weight(source,row);
            if (w>value) { value=w; result=row; }
        }
        return result;
    }

    bool search(const Rows &allowed, const Rows &rows) {
        ++nodes;
        long long constant = 2*(edges-degree[special]), linear = 2*degree[special];
        for (int i=0; i<n; ++i) if (i!=special) {
            linear += (rows[i]>>special)&1;
            constant += std::popcount(rows[i] & ~(Mask(1)<<special));
        }
        const long long m = n-1;
        const Cubic gap{15*m-27*std::popcount(rows[special]),
                       15*m*m-27*linear,5*m*m*m-27*constant};
        if (gap.positive_away_from_zero(interval,interval==n-1)) {
            leaves.insert({interval,interval==n-1,gap.b,gap.c,gap.d});
            ++terminal;
            return true;
        }

        // A legal pair cannot be present in both rows. Its two children cover
        // every admissible orientation, including one leaving this pair blank.
        int a=-1,b=-1,best_gain=-1;
        Mask arow=0,brow=0;
        for (int i=0; i<n; ++i) {
            for (Mask bits=rows[i] & ~((Mask(2)<<i)-1); bits; bits&=bits-1) {
                const int j=first(bits);
                if (!(rows[j] & (Mask(1)<<i))) continue;
                const Mask r=best(i,allowed[i] & ~(Mask(1)<<j));
                const Mask s=best(j,allowed[j] & ~(Mask(1)<<i));
                const int li=weight(i,rows[i])-weight(i,r), lj=weight(j,rows[j])-weight(j,s);
                const int gain=100*std::min(li,lj)+li+lj;
                if (gain>best_gain) {a=i;b=j;arow=r;brow=s;best_gain=gain;}
            }
        }
        if (a<0) { failure=gap; witness=rows; return false; }
        ++refined;
        Rows next_allow=allowed, next_rows=rows;
        next_allow[a] &= ~(Mask(1)<<b); next_rows[a]=arow;
        if (!search(next_allow,next_rows)) return false;
        next_allow=allowed; next_rows=rows;
        next_allow[b] &= ~(Mask(1)<<a); next_rows[b]=brow;
        return search(next_allow,next_rows);
    }

    bool verify() {
        Rows allowed{},rows{};
        for (int i=0; i<n; ++i) allowed[i]=full & ~(Mask(1)<<i);
        for (special=0; special<n; ++special) for(interval=0; interval<n; ++interval) {
            for (int i=0; i<n; ++i) rows[i]=best(i,allowed[i]);
            if (!search(allowed,rows)) return false;
        }
        return true;
    }
};

int main(int argc, char **argv) {
    if (argc!=3) return 2;
    const int n=std::atoi(argv[1]);
    if (n<3 || n>capacity) return 2;
    std::string word;
    unsigned long long total=0,max_nodes=0;
    int index=0;
    while (std::getline(std::cin,word)) {
        Census c(n,word);
        if (!c.verify()) {
            std::cerr<<"negative-gap "<<index<<" special "<<c.special<<" interval "<<c.interval<<" cubic "
                     <<c.failure.b<<' '<<c.failure.c<<' '<<c.failure.d<<" rows";
            for (int i=0;i<n;++i) std::cerr<<' '<<c.witness[i];
            std::cerr<<'\n';
            return 1;
        }
        std::cout<<index<<' '<<c.edges<<' '<<c.nodes<<' '<<c.refined<<' '<<c.terminal<<'\n';
        total+=c.nodes;
        max_nodes=std::max(max_nodes,c.nodes);
        ++index;
    }
    std::ofstream proofs(argv[2]);
    for (const auto &leaf: leaves) {
        proofs<<leaf[0]<<' '<<leaf[1]<<' '<<leaf[2]<<' '<<leaf[3]<<' '<<leaf[4]<<'\n';
    }
    proofs.close();
    if (!proofs) throw std::runtime_error("unable to save the cubic certificate");
    std::cerr<<"families "<<index<<" vertex_intervals "<<static_cast<unsigned long long>(index)*n*n
             <<" nodes "<<total<<" max_per_family "<<max_nodes<<'\n';
}
