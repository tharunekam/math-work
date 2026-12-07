#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Triangle = std::uint16_t;

bool has_three(const std::vector<Triangle>& triples) {
    for (unsigned a = 0; a < triples.size(); ++a)
        for (unsigned b = 0; b < a; ++b)
            if ((triples[a] & triples[b]) == 0)
                for (unsigned c = 0; c < b; ++c)
                    if (((triples[a] | triples[b]) & triples[c]) == 0) return true;
    return false;
}

// One color class has disjoint blocks. Assign the remaining block that can use
// the fewest occupied colors, treating yet-unused colors as interchangeable.
bool colorable(const std::vector<Triangle>& triples, unsigned remaining, int cap,
               std::vector<Triangle>& colors) {
    if (!remaining) return true;
    int best = -1, fewest = 100;
    for (unsigned x = remaining; x; x &= x-1) {
        int i = std::countr_zero(x);
        int avail = 0;
        for (Triangle used : colors) avail += ((used & triples[i]) == 0);
        if (avail < fewest) { best = i; fewest = avail; }
    }
    const auto t = triples[best];
    const unsigned left = remaining ^ (1U << best);
    for (std::size_t index = 0; index < colors.size(); ++index) {
        if (colors[index] & t) continue;
        colors[index] |= t;
        bool ok = colorable(triples, left, cap, colors);
        colors[index] ^= t;
        if (ok) return true;
    }
    if (static_cast<int>(colors.size()) == cap) return false;
    colors.push_back(t);
    bool ok = colorable(triples, left, cap, colors);
    colors.pop_back();
    return ok;
}

int main(int argc, char** argv) {
    if (argc != 3) throw std::runtime_error("census DATA OUTPUT");
    std::vector<Triangle> code, pairs;
    for (int a = 0; a < 11; ++a) for (int b = a+1; b < 11; ++b) {
        pairs.push_back((1<<a)|(1<<b));
        for (int c = b+1; c < 11; ++c) code.push_back((1<<a)|(1<<b)|(1<<c));
    }
    std::ofstream output(argv[2]);
    output << "triples,rows,match_three,core_omits_a_triple,triple_coloring_fits,meets_all_critical_tests\n";
    for (int d = 7; d <= 17; ++d) {
        auto path = std::filesystem::path(argv[1]) / ("layer-"+std::to_string(d)+".bin");
        std::ifstream in(path, std::ios::binary);
        if (!in) throw std::runtime_error(path.string());
        unsigned total=0, match=0, peeled=0, fits=0, residual=0;
        std::array<unsigned char,18> raw{};
        while(in.read(reinterpret_cast<char*>(raw.data()),raw.size())) {
            ++total;
            std::vector<Triangle> triples;
            for (int i=0; i<d; ++i) triples.push_back(code.at(raw[i]));
            if (!has_three(triples)) continue;
            ++match;
            std::vector<Triangle> blocks=triples;
            for (auto pair : pairs) {
                if (std::none_of(triples.begin(),triples.end(),[=](Triangle t){return (t&pair)==pair;})) blocks.push_back(pair);
            }
            if (blocks.size()!=static_cast<unsigned>(55-2*d)) throw std::runtime_error("linearity");
            std::vector<Mask> adj(blocks.size());
            for (unsigned a=0;a<blocks.size();++a) for(unsigned b=0;b<a;++b)
                if (blocks[a]&blocks[b]) { adj[a]|=Mask(1)<<b; adj[b]|=Mask(1)<<a; }
            Mask core=(Mask(1)<<blocks.size())-1;
            while (true) {
                Mask next=core;
                for (Mask x=core;x;x&=x-1) {
                    auto i=std::countr_zero(x);
                    if (std::popcount(adj[i]&core)<11) next ^= Mask(1)<<i;
                }
                if (next==core) break;
                core=next;
            }
            unsigned full=(1U<<d)-1;
            if ((core&full)!=full) { ++peeled; continue; }
            std::array<int,11> degrees{};
            for (Mask x=core&~Mask(full);x;x&=x-1) {
                Triangle pair=blocks[std::countr_zero(x)];
                for (unsigned v=0;v<11;++v) degrees[v]+=((pair>>v)&1U);
            }
            int cap=10-*std::max_element(degrees.begin(),degrees.end());
            std::vector<Triangle> colors;
            colors.reserve(d);
            if (cap>0 && cap*3>=d && colorable(triples,full,cap,colors)) ++fits;
            else ++residual;
        }
        if(in.gcount()!=0) throw std::runtime_error("short record");
        output<<d<<','<<total<<','<<match<<','<<peeled<<','<<fits<<','<<residual<<'\n';
    }
}
