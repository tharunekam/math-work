// Enumerate a smallest closed, binary-independent family of five-element faces.
// One input line gives the ground size and the masks in a minimum vertex link.
// The apex is implicit. Run: five_set_carriers MAX_FACES NODE_BUDGET < links.txt.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned;
using Word = std::uint64_t;

struct Search {
    int vertices, base, cap, minimum, slots;
    std::uint64_t limit, nodes = 0, dependent = 0, terminals = 0;
    bool cut = false;
    std::vector<Mask> link, ridge, facet;
    std::vector<std::size_t> chosen;
    std::vector<int> ridge_id, occurrences, vertex_degree, edge_degree, triangle_degree;
    std::vector<std::array<int, 5>> boundary;
    std::vector<std::array<Mask, 10>> edges, triangles;
    std::vector<std::vector<std::size_t>> cofaces;
    std::vector<std::vector<Word>> pivots;
    std::vector<bool> in_link, unavailable;
    int edge_deficit = 0, triangle_deficit = 0;

    static void change_degree(std::vector<int>& degrees, int& deficit,
                              Mask face, int lower_bound, int change) {
        auto needed = [lower_bound](int d) { return d ? std::max(0, lower_bound-d) : 0; };
        int before = degrees[face];
        degrees[face] += change;
        deficit += needed(degrees[face]) - needed(before);
    }

    Search(int v, int n, std::uint64_t budget, std::vector<Mask> input)
        : vertices(v), base(v-1), cap(n), minimum(input.size()),
          slots(0), limit(budget), link(std::move(input)), ridge_id(1u<<base, -1),
          vertex_degree(base), edge_degree(1u<<base), triangle_degree(1u<<base) {
        for (Mask m=0; m<(1u<<base); ++m) {
            if (std::popcount(m) == 4) {
                ridge_id[m] = ridge.size();
                ridge.push_back(m);
            }
            if (std::popcount(m) == 5) facet.push_back(m);
        }
        slots = (ridge.size()+63)/64;
        occurrences.resize(ridge.size());
        in_link.resize(ridge.size());
        cofaces.resize(ridge.size());
        pivots.resize(ridge.size());
        unavailable.resize(facet.size());
        for (Mask r : link) {
            if (r>=(1u<<base) || ridge_id[r]<0 || in_link[ridge_id[r]])
                throw std::invalid_argument("invalid link facet");
            in_link[ridge_id[r]] = true;
            occurrences[ridge_id[r]] = 1;
            for (Mask b=r; b; b&=b-1) ++vertex_degree[std::countr_zero(b)];
            for (Mask s=r; s; s=(s-1)&r) {
                if (std::popcount(s)==2) change_degree(edge_degree, edge_deficit, s, 4, 1);
                if (std::popcount(s)==3) change_degree(triangle_degree, triangle_deficit, s, 3, 1);
            }
        }
        for (std::size_t j=0; j<facet.size(); ++j) {
            auto &r = boundary.emplace_back();
            auto &e = edges.emplace_back();
            auto &t = triangles.emplace_back();
            int ir=0, ie=0, it=0;
            for (Mask b=facet[j]; b; b&=b-1) {
                int id = ridge_id[facet[j]^(b&-b)];
                r[ir++] = id;
                cofaces[id].push_back(j);
            }
            for (Mask s=facet[j]; s; s=(s-1)&facet[j]) {
                if (std::popcount(s)==2) e[ie++] = s;
                if (std::popcount(s)==3) t[it++] = s;
            }
        }
    }

    // A ridge-disjoint boundary on five base vertices can be welded to its
    // base five-face, removing four facets of a closed independent family.
    bool link_has_weld() const {
        for (const auto& rows : boundary) {
            if (!std::all_of(rows.begin(), rows.end(), [&](int r){ return in_link[r]; }))
                continue;
            bool isolated = true;
            for (int r : rows) {
                for (Mask b=ridge[r]; b; b&=b-1)
                    if (triangle_degree[ridge[r]^(b&-b)] != 2) isolated = false;
            }
            if (isolated) return true;
        }
        return false;
    }

    // Eliminate on non-link rows. Any residual cycle on the link rows is
    // filled by the original apex cones, giving exactly the true rank test.
    int insert(std::size_t j) {
        std::vector<Word> w(slots);
        for (int r : boundary[j])
            if (!in_link[r]) w[r/64] |= Word(1)<<(r%64);
        for (int a=0; a<slots; ) {
            if (!w[a]) { ++a; continue; }
            int p = 64*a + std::countr_zero(w[a]);
            if (pivots[p].empty()) { pivots[p]=std::move(w); return p; }
            for (int i=a; i<slots; ++i) w[i] ^= pivots[p][i];
        }
        ++dependent;
        return -1;
    }

    void count(std::size_t j, int change) {
        for (int r : boundary[j]) occurrences[r] += change;
        for (Mask b=facet[j]; b; b&=b-1) vertex_degree[std::countr_zero(b)] += change;
        for (Mask e : edges[j]) change_degree(edge_degree, edge_deficit, e, 4, change);
        for (Mask t : triangles[j]) change_degree(triangle_degree, triangle_deficit, t, 3, change);
    }

    void search(int used) {
        if (cut) return;
        if (++nodes>limit) { cut=true; return; }
        int remaining=cap-minimum-int(chosen.size()), degree_deficit=0;
        Mask required=0, deficient=0;
        for (int i=0; i<base; ++i) {
            int gap=std::max(0, minimum-vertex_degree[i]);
            if (gap>remaining) return;
            degree_deficit += gap;
            if (gap) deficient |= 1u<<i;
            if (gap && gap==remaining) required |= 1u<<i;
        }
        if (degree_deficit>5*remaining || edge_deficit>10*remaining ||
            triangle_deficit>10*remaining) return;

        std::vector<int> pending;
        for (Mask m : link)
            if (occurrences[ridge_id[m]]==1) pending.push_back(ridge_id[m]);
        for (auto j : chosen)
            for (int r : boundary[j])
                if (!in_link[r] && occurrences[r]==1) pending.push_back(r);
        if (pending.empty()) {
            if (degree_deficit==0) {
                ++terminals;
                std::cout<<"terminal "<<vertices<<' '<<minimum;
                for (auto j : chosen) std::cout<<' '<<facet[j];
                std::cout<<'\n';
            }
            return;
        }
        if (int(pending.size())>5*remaining) return;

        std::vector<int> incompatible;
        std::vector<std::size_t> best;
        int minimum_cover=degree_deficit-5*(remaining-1), possible_bonus=0;
        Mask label_limit=1u<<std::min(used+1,base);
        for (int r : pending) {
            if (std::all_of(incompatible.begin(), incompatible.end(), [&](int s) {
                        return std::popcount(ridge[r]|ridge[s])>5;
                    })) {
                incompatible.push_back(r);
                if (int(incompatible.size())>remaining) return;
            }
            std::vector<std::size_t> options;
            for (auto j : cofaces[r]) {
                Mask m=facet[j];
                if (m>=label_limit || unavailable[j] || (m&required)!=required ||
                    std::popcount(m&deficient)<minimum_cover) continue;
                options.push_back(j);
                // A face using a fresh label covers only one current pending
                // ridge. Count each possible positive saving once.
                if (int(pending.size())>remaining && m<(1u<<used)) {
                    int first=r, hits=0;
                    for (int a : boundary[j])
                        if (occurrences[a]==1) { first=std::min(first,a); ++hits; }
                    if (r==first) possible_bonus += hits-1;
                }
            }
            if (options.empty()) return;
            if (best.empty() || options.size()<best.size()) best=std::move(options);
        }
        if (int(pending.size())>remaining+possible_bonus) return;
        for (auto j : best) {
            unavailable[j]=true;
            int pivot=insert(j);
            if (pivot>=0) {
                count(j,1);
                chosen.push_back(j);
                search(std::max(used,int(std::bit_width(facet[j]))));
                chosen.pop_back();
                count(j,-1);
                pivots[pivot].clear();
            }
            if (cut) break;
        }
        for (auto j : best) unavailable[j]=false;
    }

    void run() {
        int used=0;
        for (Mask r : link) used=std::max(used,int(std::bit_width(r)));
        bool welded=link_has_weld();
        if (!welded) search(used);
        std::cout<<"v "<<vertices<<" L";
        for (Mask r : link) std::cout<<' '<<r;
        std::cout<<" welded "<<welded<<" nodes "<<nodes<<" cut "<<cut
                 <<" dependent "<<dependent<<" terminals "<<terminals<<std::endl;
    }
};

int main(int argc, char**argv) {
    if (argc!=3) return 2;
    int n=std::stoi(argv[1]);
    auto budget=std::stoull(argv[2]);
    if (n<1 || n>32) return 2;
    for (std::string line; std::getline(std::cin,line); ) {
        std::istringstream in(line);
        int v;
        if (!(in>>v) || v<7 || v>19) return 2;
        std::vector<Mask> rows;
        for (Mask r; in>>r; ) rows.push_back(r);
        if (rows.empty() || int(rows.size())>n) return 2;
        Search board(v,n,budget,std::move(rows));
        board.run();
        if (board.cut) return 3;
    }
}
