#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>

struct Edge { int ends, length, direction; };

int main() {
    constexpr int width = 5, height = 4, nsites = width * height;
    constexpr int subsets = 1 << nsites;
    std::array<std::vector<Edge>, nsites> stars;
    std::map<int, std::vector<Edge>> lengths;
    std::map<std::pair<int,int>, int> directions;
    for (int i = 0; i < nsites; ++i) for (int j = i + 1; j < nsites; ++j) {
        int dx = j % width - i % width, dy = j / width - i / width;
        if (dx < 0 || (dx == 0 && dy < 0)) { dx = -dx; dy = -dy; }
        const auto key = std::make_pair(dx, dy);
        const auto dir = directions.emplace(key, directions.size()).first->second;
        const Edge e{(1 << i) | (1 << j), dx*dx + dy*dy, dir};
        lengths[e.length].push_back(e);
        stars[i].push_back(e);
        stars[j].push_back(e);
    }
    std::vector<std::uint8_t> smallest(subsets, 7);
    for (const auto& [d, edges] : lengths) {
        for (unsigned i=0; i<edges.size(); ++i) for (unsigned j=0; j<i; ++j) {
            if (edges[i].direction == edges[j].direction) continue;
            for (unsigned k=0; k<j; ++k) {
                if (edges[k].direction==edges[i].direction || edges[k].direction==edges[j].direction) continue;
                const unsigned mask=edges[i].ends|edges[j].ends|edges[k].ends;
                smallest[mask]=std::min<std::uint8_t>(smallest[mask], std::popcount(mask));
            }
        }
    }
    for (int bit=1; bit<subsets; bit*=2)
        for (int base=0; base<subsets; base+=2*bit) for (int j=0; j<bit; ++j)
            smallest[base+bit+j]=std::min(smallest[base+bit+j],smallest[base+j]);
    std::array<std::array<int,8>,nsites+1> profiles{};
    std::array<int,8> witness; witness.fill(-1);
    int previous=0, tested=0, below=0;
    std::array<int, 26> multiplicity{};
    for (int iter=0; iter<subsets; ++iter) {
        const int mask=iter^(iter/2);
        if (iter) {
            const int flip=mask^previous, vertex=std::countr_zero(static_cast<unsigned>(flip));
            const int sign=(mask & flip) ? 1 : -1;
            for (const auto& e:stars[vertex]) if (mask & (e.ends^flip)) multiplicity[e.length]+=sign;
        }
        previous=mask;
        const int n=std::popcount(static_cast<unsigned>(mask));
        int rare=0;
        for (int v:multiplicity) if (0<v && v<=n) ++rare;
        ++tested;
        if (rare<n/2) { ++below; const auto k=smallest[mask]; ++profiles[n][k]; if (witness[k]<0) witness[k]=mask; }
    }
    std::cout << "{\"width\":"<<width<<",\"height\":"<<height<<",\"subsets\":"<<tested<<",\"below_floor_half\":"<<below<<",\"profiles\":[";
    bool first=true;
    for(int n=0;n<=nsites;++n) for(int k=3;k<=7;++k) if(profiles[n][k]) {
        if(!first)std::cout<<','; first=false;
        std::cout<<"["<<n<<","<<k<<","<<profiles[n][k]<<"]";
    }
    std::cout<<"],\"first_masks_by_minimum\":[";
    for(int k=3;k<=7;++k){if(k>3)std::cout<<",";std::cout<<"["<<k<<","<<witness[k]<<"]";}
    std::cout<<"]}\n";
}
