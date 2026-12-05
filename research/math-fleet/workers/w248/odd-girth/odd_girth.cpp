#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Matrix = std::array<uint16_t,4>;

static Matrix right_neighbor(Matrix x, char step, int n) {
    auto [a,b,c,d] = x;
    auto mod = [n](int k) { return static_cast<uint16_t>((k + n) % n); };
    if (step == 's') return {b,mod(-a),d,mod(-c)};
    if (step == 't') return {a,mod(b+a),c,mod(d+c)};
    return {a,mod(b-a),c,mod(d-c)};
}

static uint64_t key(Matrix x, int n) {
    Matrix opposite = x;
    for (auto &v : opposite) v = (n-v) % n;
    x = std::min(x, opposite);
    uint64_t k = 0;
    for (uint16_t v : x) k = (k << 16) | v;
    return k;
}

struct Node {
    Matrix matrix;
    uint32_t parent;
    char step;
    uint16_t distance;
};

static std::string path(const std::vector<Node> &nodes, uint32_t index) {
    std::string result;
    while (index) {
        result += nodes[index].step;
        index = nodes[index].parent;
    }
    std::reverse(result.begin(),result.end());
    return result;
}

static char inverse(char generator) {
    if (generator == 't') return 'T';
    if (generator == 'T') return 't';
    if (generator == 's') return 'S';
    return 's';
}

static void explore(int n) {
    const Matrix identity{1,0,0,1};
    std::vector<Node> nodes{{identity,0,0,0}};
    std::unordered_map<uint64_t,uint32_t> visited{{key(identity,n),0}};
    std::vector<uint32_t> layers;
    uint32_t first = 0, limit = 1;
    for (uint16_t depth=0;first<limit;++depth) {
        layers.push_back(limit-first);
        for (uint32_t id=first;id<limit;++id) {
            const Matrix x=nodes[id].matrix;
            for (char letter : {'t','T','s'}) {
                Matrix y=right_neighbor(x,letter,n);
                if (nodes.size() >= UINT32_MAX)
                    throw std::runtime_error("certificate ball exceeds the node index capacity");
                auto [position,inserted]=visited.emplace(key(y,n),nodes.size());
                if (inserted) {
                    nodes.push_back({y,id,letter,static_cast<uint16_t>(depth+1)});
                } else if (letter=='t' && nodes[position->second].distance==depth) {
                    auto word=path(nodes,id);
                    word+=letter;
                    const auto end=path(nodes,position->second);
                    for (auto j=end.rbegin();j!=end.rend();++j) word+=inverse(*j);
                    std::cout << "{\"n\":" << n << ",\"depth\":" << depth
                              << ",\"odd_girth\":" << word.size()
                              << ",\"word\":\"" << word << "\",\"projective_spheres\":[";
                    for (size_t j=0;j<layers.size();++j)
                        std::cout << (j?",":"") << layers[j];
                    std::cout << "]}" << std::endl;
                    return;
                }
            }
        }
        first=limit;
        limit=nodes.size();
    }
    throw std::runtime_error("no horizontal translation edge at an odd level");
}

int main(int argc,char **argv) {
    for (int j=1;j<argc;++j) {
        int n=std::stoi(argv[j]);
        if (n<3 || n>32767 || n%2==0) return 64;
        explore(n);
    }
}
