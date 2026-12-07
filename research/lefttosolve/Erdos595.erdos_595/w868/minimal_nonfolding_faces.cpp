// Enumerate all inclusion-minimal nonfolding subfamilies of host triangles at
// the sharp 29-edge threshold. Input is the independently verified 11-vertex catalogue.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint32_t;
using Face = std::array<int, 3>;
using Graph = std::array<Mask, 29>;

bool extend(const Graph &conflict, Mask left, const std::array<unsigned,29> &available) {
    if (!left) return true;
    int select = std::countr_zero(left), best = 4;
    for (Mask rest = left; rest; rest &= rest-1) {
        int v = std::countr_zero(rest), count = std::popcount(available[v]);
        if (count == 0) return false;
        if (count < best) { best = count; select = v; }
    }
    for (unsigned colours = available[select]; colours; colours &= colours-1) {
        unsigned colour = colours & -colours;
        auto child = available;
        for (Mask rest = conflict[select]; rest; rest &= rest-1) {
            child[std::countr_zero(rest)] &= ~colour;
        }
        if (extend(conflict, left ^ (1u << select), child)) return true;
    }
    return false;
}

bool folds(const std::vector<Face> &faces, Mask active) {
    if (!active) return true;
    Graph conflict{};
    for (Mask rest = active; rest; rest &= rest-1) {
        const Face &f = faces[std::countr_zero(rest)];
        for (int x : f) for (int y : f) if (x != y) conflict[x] |= 1u << y;
    }
    std::array<unsigned,29> available;
    available.fill(7);
    const Face &first = faces[std::countr_zero(active)];
    for (int i = 0; i < 3; ++i) available[first[i]] = 1u << i;
    return extend(conflict, (1u<<29)-1, available);
}

struct Search {
    const std::vector<Face> &faces;
    std::map<Mask,bool> nonfold;
    std::vector<Mask> minimal;
    bool walk(Mask active) {
        if (auto p = nonfold.find(active); p != nonfold.end()) return p->second;
        bool bad = !folds(faces, active);
        nonfold[active] = bad;
        if (bad) {
            bool isMinimal = true;
            for (Mask rest = active; rest; rest &= rest-1) {
                if (walk(active ^ (rest & -rest))) isMinimal = false;
            }
            if (isMinimal) minimal.push_back(active);
        }
        return bad;
    }
};

int main(int argc, char **argv) {
    if (argc != 2) throw std::runtime_error("pass the path to eleven-positive.g6");
    std::ifstream input(argv[1]);
    if (!input) throw std::runtime_error("cannot open catalogue");
    int ambient = 0, nonfolding = 0;
    std::map<int,int> minimumSizes;
    std::string word;
    while (input >> word) {
        if (word.length()!=11 || word[0]-63!=11) throw std::runtime_error("invalid graph6 length or order");
        std::array<unsigned,11> graph{};
        int pos=0;
        for(int v=0;v<11;++v) for(int u=0;u<v;++u,++pos) {
            if ((word[1+pos/6]-63) & (32 >> (pos%6))) {
                graph[u]|=1u<<v;graph[v]|=1u<<u;
            }
        }
        std::array<std::array<int,11>,11> labels{};
        int edges=0;
        for(int u=0;u<11;++u) for(int v=u+1;v<11;++v) {
            if (graph[u] & (1u<<v)) labels[u][v]=edges++;
        }
        if (edges!=29) continue;
        ++ambient;
        std::vector<Face> faces;
        for(int x=0;x<11;++x) for(int y=x+1;y<11;++y) for(int z=y+1;z<11;++z) {
            if ((graph[x] & (1u<<y)) && (graph[x] & graph[y] & (1u<<z))) {
                faces.push_back({labels[x][y],labels[x][z],labels[y][z]});
            }
        }
        if(faces.size()>=32) throw std::runtime_error("face mask capacity exceeded");
        Search search{faces,{},{}};
        Mask full = (1u<<faces.size())-1;
        nonfolding += search.walk(full);
        unsigned bad=0;
        for(auto &[subset,value]:search.nonfold) if(value)++bad;
        std::sort(search.minimal.begin(),search.minimal.end());
        std::cout << word << " " << faces.size() << " " << bad << " " << search.minimal.size();
        for(Mask family:search.minimal) {
            std::cout << " " << family;
            ++minimumSizes[std::popcount(family)];
        }
        std::cout << std::endl;
    }
    std::cout << "hosts " << ambient << ", nonfolding " << nonfolding << '\n';
    for(auto [k,n]:minimumSizes) std::cout << "minimal labelled families of " << k << " triangles " << n << '\n';
}
