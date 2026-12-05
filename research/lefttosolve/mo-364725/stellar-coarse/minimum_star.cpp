// Search all binary-independent completions of a fixed minimum vertex link.
// Each input line is d followed by d triangle bitmasks. Vertex zero is the apex.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = unsigned;
using Bits = std::array<uint64_t, 16>;

struct StarSearch {
    const int ambient, cap, minimum_degree, shard, shard_count;
    std::vector<Mask> triangles, tetrahedra;
    std::vector<int> triangle_id, tetrahedron_id, degrees, vertex_degree, edge_degree;
    std::vector<std::array<int, 4>> boundary;
    std::vector<std::vector<int>> cofaces;
    std::vector<char> selected, forbidden;
    std::vector<Bits> basis;
    std::vector<int> history;
    int open = 0, vertex_deficit = 0, edge_deficit = 0;
    uint64_t visits = 0, dependencies = 0, closed = 0;

    StarSearch(int n, int limit, int degree, int piece=0, int total=1)
        : ambient(n), cap(limit), minimum_degree(degree), shard(piece), shard_count(total), triangle_id(1u << n),
          tetrahedron_id(1u << n), vertex_degree(n), edge_degree(1u << n) {
        if (n < 4 || n > 19) std::abort();
        for (Mask mask=1; mask < (1u << n); ++mask) {
            if (std::popcount(mask) == 3) {
                triangle_id[mask] = triangles.size();
                triangles.push_back(mask);
            }
            if (std::popcount(mask) == 4) {
                tetrahedron_id[mask] = tetrahedra.size();
                tetrahedra.push_back(mask);
            }
        }
        cofaces.resize(triangles.size());
        for (size_t j=0; j<tetrahedra.size(); ++j) {
            Mask top = tetrahedra[j];
            std::array<int,4> faces;
            int index = 0;
            for (Mask remaining=top; remaining; remaining &= remaining-1) {
                int ridge = triangle_id[top ^ (remaining & -remaining)];
                faces[index++] = ridge;
                cofaces[ridge].push_back(j);
            }
            boundary.push_back(faces);
        }
        degrees.resize(triangles.size());
        basis.resize(triangles.size());
        selected.resize(tetrahedra.size());
        forbidden.resize(tetrahedra.size());
    }

    static int deficit_change(int before, int required) {
        if (before == 0) return required-1;
        return before < required ? -1 : 0;
    }

    void change_degrees(int top, int direction) {
        for (Mask rest=tetrahedra[top]; rest; rest &= rest-1) {
            Mask bit = rest & -rest;
            int vertex = std::countr_zero(bit);
            int previous = vertex_degree[vertex];
            vertex_degree[vertex] += direction;
            vertex_deficit += direction * deficit_change(
                std::min(previous,vertex_degree[vertex]),minimum_degree);
            for (Mask later=rest^bit; later; later &= later-1) {
                Mask edge = bit | (later & -later);
                previous = edge_degree[edge];
                edge_degree[edge] += direction;
                edge_deficit += direction * deficit_change(
                    std::min(previous,edge_degree[edge]),3);
            }
        }
        for (int ridge : boundary[top]) {
            open -= degrees[ridge] == 1;
            degrees[ridge] += direction;
            open += degrees[ridge] == 1;
        }
    }

    int add(int top) {
        Bits reduced{};
        int highest = 0;
        for (int ridge : boundary[top]) {
            reduced[ridge/64] |= uint64_t(1) << (ridge%64);
            highest = std::max(highest,ridge/64);
        }
        int pivot;
        for (;;) {
            while (highest >= 0 && !reduced[highest]) --highest;
            if (highest < 0) {
                ++dependencies;
                return -1;
            }
            pivot = 64*highest + 63 - std::countl_zero(reduced[highest]);
            if (!basis[pivot][highest]) break;
            for (int w=0; w<=highest; ++w) reduced[w] ^= basis[pivot][w];
        }
        basis[pivot] = reduced;
        change_degrees(top,1);
        selected[top] = true;
        history.push_back(top);
        return pivot;
    }

    void remove(int top, int pivot) {
        history.pop_back();
        selected[top] = false;
        change_degrees(top,-1);
        basis[pivot] = {};
    }

    bool owns_prefix() const {
        // The four coface decisions are canonical for this fixed input link. A final
        // hash avalanche distributes even vertex bitmasks across power-of-two shards.
        uint64_t h = 0x243f6a8885a308d3ULL;
        for (int j=minimum_degree; j<minimum_degree+4; ++j)
            h ^= tetrahedra[history[j]] + 0x9e3779b97f4a7c15ULL + (h<<6) + (h>>2);
        h = (h^(h>>30))*0xbf58476d1ce4e5b9ULL;
        h = (h^(h>>27))*0x94d049bb133111ebULL;
        return (h^(h>>31)) % shard_count == static_cast<unsigned>(shard);
    }

    void visit(int used_vertices) {
        if (shard_count>1 && int(history.size())==minimum_degree+4 && !owns_prefix())
            return;
        ++visits;
        if (!open) {
            if (!vertex_deficit && (shard==0 || int(history.size())>=minimum_degree+4)) {
                ++closed;
                std::cerr << "core ";
                for (int top : history) std::cerr << tetrahedra[top] << ',';
                std::cerr << '\n';
            }
            return;
        }
        const int left = cap - history.size();
        if (!left || open > 4*left || vertex_deficit > 4*left || edge_deficit > 6*left)
            return;

        std::array<int,19> best{}, current{};
        int choices = 1000;
        const Mask old_bound = 1u << used_vertices;
        const Mask new_bound = 1u << std::min(ambient,used_vertices+1);
        int extra_coverage = 0;
        for (int top : history) {
            for (int ridge : boundary[top]) {
                if (degrees[ridge] != 1) continue;
                int count = 0;
                for (int candidate : cofaces[ridge]) {
                    if (tetrahedra[candidate] >= new_bound || selected[candidate] || forbidden[candidate])
                        continue;
                    current[count++] = candidate;
                    // A tetrahedron with a fresh vertex covers at most one current open row.
                    if (open <= left || tetrahedra[candidate] >= old_bound) continue;
                    int first = 1000, hits = 0;
                    for (int face : boundary[candidate]) {
                        if (degrees[face] == 1) {
                            first = std::min(first,face);
                            ++hits;
                        }
                    }
                    if (first == ridge) extra_coverage += hits-1;
                }
                if (!count) return;
                if (count < choices) {
                    choices = count;
                    best = current;
                }
            }
        }
        if (open > left+extra_coverage) return;
        // First chosen coface partitions the descendants. Existing labels precede the fresh label.
        for (int j=0; j<choices; ++j) {
            int top = best[j];
            int pivot = add(top);
            if (pivot >= 0) {
                visit(std::max(used_vertices,int(std::bit_width(tetrahedra[top]))));
                remove(top,pivot);
            }
            forbidden[top] = true;
        }
        for (int j=0; j<choices; ++j) forbidden[best[j]] = false;
    }

    void run(const std::vector<Mask>& link) {
        int used = 1;
        for (Mask ridge : link) {
            Mask top = 1u | (ridge << 1);
            used = std::max(used,int(std::bit_width(top)));
            if (add(tetrahedron_id[top]) < 0) std::abort();
        }
        for (size_t i=0; i<tetrahedra.size(); ++i)
            if (tetrahedra[i]&1u) forbidden[i] = true;
        visit(used);
    }
};

int main(int argc, char** argv) {
    if (argc != 2 && argc != 4) return 2;
    int cap = std::atoi(argv[1]), degree;
    int shard = argc==4 ? std::atoi(argv[2]) : 0;
    int total = argc==4 ? std::atoi(argv[3]) : 1;
    if (total<1 || shard<0 || shard>=total) return 2;
    while (std::cin >> degree) {
        std::vector<Mask> link(degree);
        int vertices = 0;
        for (Mask& facet : link) {
            std::cin >> facet;
            vertices = std::max(vertices,int(std::bit_width(facet)));
        }
        int ambient = 4*cap/degree;
        if (ambient < 8 || vertices+1 > ambient) continue;
        StarSearch search(ambient,cap,degree,shard,total);
        search.run(link);
        std::cout << "d=" << degree << " cap=" << ambient << " link=";
        for (Mask facet : link) std::cout << facet << ',';
        std::cout << " visits=" << search.visits << " dependent=" << search.dependencies
                  << " closed=" << search.closed << std::endl;
    }
}
