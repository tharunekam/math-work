// Enumerate unlabeled ten-edge graphs on eight labeled points using complete orbits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr int vertices = 8, edges = 28;
    std::array<std::array<int,vertices>,vertices> id{};
    std::array<int,edges> endpoints_a{}, endpoints_b{};
    int index = 0;
    for (int a=0; a<vertices; ++a) for(int b=a+1; b<vertices; ++b) {
        endpoints_a[index]=a; endpoints_b[index]=b;
        id[a][b]=id[b][a]=index++;
    }
    std::array<int,vertices> permutation{0,1,2,3,4,5,6,7};
    std::vector<std::array<unsigned,edges>> images;
    do {
        std::array<unsigned,edges> image{};
        for(int e=0; e<edges; ++e) {
            image[e]=1u << id[permutation[endpoints_a[e]]][permutation[endpoints_b[e]]];
        }
        images.push_back(image);
    } while (std::next_permutation(permutation.begin(),permutation.end()));

    std::vector<std::uint64_t> seen((1u<<edges)/64);
    unsigned graph=(1u<<10)-1;
    while(graph < (1u<<edges)) {
        if (!(seen[graph/64] & (std::uint64_t(1)<<(graph%64)))) {
            std::array<int,10> chosen{};
            unsigned old=graph;
            for(int i=0; i<10; ++i) { chosen[i]=__builtin_ctz(old); old &= old-1; }
            std::cout << graph << '\n';
            for(const auto &image:images) {
                unsigned moved=0;
                for(int e:chosen) moved |= image[e];
                seen[moved/64] |= std::uint64_t(1)<<(moved%64);
            }
        }
        unsigned low=graph & -graph, raised=graph+low;
        graph=raised|(((graph^raised)>>2)/low);
    }
}
