#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <string>

namespace cube6 {

using Graph = std::array<std::uint32_t,6>;
using U32 = std::uint32_t;
using Histogram = std::array<int,5>;

inline int site(int x,int i) { return (x&((1<<i)-1)) + ((x>>(i+1))<<i); }
inline int vertex(int k,int i) { return (k&((1<<i)-1)) + ((k>>i)<<(i+1)); }
inline bool retained(const Graph&g,int x,int i) { return (g[i]>>site(x,i))&1u; }

inline Graph parse(const std::string& a, const std::string& b, const std::string& c) {
    if(a.size()!=20 || b.size()!=20 || c.size()!=8) throw std::runtime_error("bad mask length");
    Graph g{};
    for(int i=0;i<5;++i) {
        auto offset=4*(4-i);
        U32 lower=std::stoul(a.substr(offset,4),nullptr,16);
        U32 upper=std::stoul(b.substr(offset,4),nullptr,16);
        g[i]=lower | (upper<<16);
    }
    g[5]=std::stoul(c,nullptr,16);
    return g;
}

inline Histogram faces(const Graph&g) {
    Histogram count{};
    for(int i=0;i<6;++i) for(int j=i+1;j<6;++j) for(int x=0;x<64;++x)
        if(!(x&((1<<i)|(1<<j)))) {
            int value=retained(g,x,i)+retained(g,x^(1<<j),i)
                    +retained(g,x,j)+retained(g,x^(1<<i),j);
            ++count[value];
        }
    return count;
}

inline U32 translate_table[32][4][256]{};
inline void translations() {
    for(int t=0;t<32;++t) for(int block=0;block<4;++block) for(unsigned m=1;m<256;++m) {
        int k=8*block+std::countr_zero(m);
        translate_table[t][block][m]=translate_table[t][block][m&(m-1)] | (U32(1)<<(k^t));
    }
}
inline U32 flip_row(U32 row,int offset) {
    const auto &t=translate_table[offset];
    return t[0][row&255] | t[1][(row>>8)&255] | t[2][(row>>16)&255] | t[3][row>>24];
}

template <typename Visit>
void for_each_image(const Graph& g, Visit visit) {
    std::array<int,6> p{0,1,2,3,4,5};
    do {
        int vertices[64]{};
        for(unsigned x=1;x<64;++x) vertices[x]=vertices[x&(x-1)] | (1<<p[std::countr_zero(x)]);
        Graph moved{};
        for(int i=0;i<6;++i) for(U32 row=g[i];row;row&=row-1) {
            int x=vertex(std::countr_zero(row),i);
            moved[p[i]] |= U32(1)<<site(vertices[x],p[i]);
        }
        for(int x=0;x<64;++x) {
            Graph image;
            for(int i=0;i<6;++i) image[i]=flip_row(moved[i],site(x,i));
            visit(image);
        }
    } while(std::next_permutation(p.begin(),p.end()));
}

} // namespace cube6
