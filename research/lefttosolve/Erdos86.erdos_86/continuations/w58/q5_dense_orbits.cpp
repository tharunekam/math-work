// Enumerate dense square-free Q5 subgraphs up to cube translations and axis permutations.
// Output fields are edge count, 80-bit axis-major mask, and labelled orbit size.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <map>
#include <stdexcept>
#include <tuple>
#include <vector>

using U32 = std::uint32_t;
using U16 = std::uint16_t;
using Mask5 = std::array<U16, 5>;
using Key = std::tuple<U32, U32, U16>;

int position(int x, int i) {
    return (x & ((1 << i) - 1)) | ((x >> (i + 1)) << i);
}
int edge(int n, int x, int i) {
    return (i << (n-1)) + position(x, i);
}
int weight(U32 mask) { return std::popcount(mask); }

struct Sym4 {
    U32 edges[4][256]{};
    U16 sites[2][256]{};
    U32 apply_edges(U32 m) const {
        return edges[0][m & 255] | edges[1][(m>>8) & 255] |
               edges[2][(m>>16) & 255] | edges[3][m>>24];
    }
    U16 apply_sites(U16 m) const { return sites[0][m & 255] | sites[1][m>>8]; }
};

std::vector<Sym4> sym;
std::array<std::vector<U32>, 25> family;
struct Mark { U32 representative; std::vector<int> ways; };
std::map<U32, Mark> normal;
std::map<Key, int> solutions;
int minimum_edges;

void build_symmetries() {
    std::array<int,4> perm{0,1,2,3};
    do {
        for (int translation = 0; translation < 16; ++translation) {
            Sym4 s;
            int site_image[16], edge_image[32];
            for (int x=0; x<16; ++x) {
                int y=translation;
                for (int i=0; i<4; ++i) if ((x>>i)&1) y ^= 1<<perm[i];
                site_image[x]=y;
                for (int i=0; i<4; ++i) if (!(x & (1<<i)))
                    edge_image[edge(4,x,i)]=edge(4,y,perm[i]);
            }
            for(int b=0;b<4;++b) for(int m=1;m<256;++m) {
                int i=std::countr_zero(unsigned(m)), rest=m&(m-1);
                s.edges[b][m]=s.edges[b][rest] | (U32(1)<<edge_image[8*b+i]);
                if(b<2) s.sites[b][m]=s.sites[b][rest] | (1u<<site_image[8*b+i]);
            }
            sym.push_back(s);
        }
    } while (std::next_permutation(perm.begin(),perm.end()));
}

void build_facets() {
    std::vector<int> free3;
    for (int g=0;g<4096;++g) {
        bool good=true;
        for(int i=0;i<3;++i) for(int j=i+1;j<3;++j)
            for(int x=0;x<8;++x) if (!(x&((1<<i)|(1<<j)))) {
                int face=(1<<edge(3,x,i)) | (1<<edge(3,x^(1<<j),i)) |
                         (1<<edge(3,x,j)) | (1<<edge(3,x^(1<<i),j));
                if ((g&face)==face) good=false;
            }
        if(good) free3.push_back(g);
    }
    U32 lift[4096]{};
    for (int g:free3) for(int i=0;i<3;++i) lift[g]|=U32((g>>(4*i))&15)<<(8*i);
    std::array<std::vector<int>,10> by_size;
    for (int g:free3) by_size[weight(g)].push_back(g);
    for(int v=0;v<256;++v) {
        int conflict=0;
        for(int x=0;x<8;++x) for(int i=0;i<3;++i)
            if (!(x&(1<<i)) && (v&(1<<x)) && (v&(1<<(x^(1<<i)))))
                conflict |= 1<<edge(3,x,i);
        for(int a:free3) {
            int needed=20-weight(a)-weight(v);
            for(int s=std::max(0,needed);s<=9;++s) for(int b:by_size[s]) {
                if(a&b&conflict) continue;
                int total=weight(a)+s+weight(v);
                if(total>24) throw std::logic_error("unrestricted Q4 bound");
                family[total].push_back(lift[a] | (lift[b]<<4) | (U32(v)<<24));
            }
        }
    }
    for(int size=22;size<=24;++size) for(U32 g:family[size]) {
        U32 best=~U32(0);
        for(const auto &s:sym) best=std::min(best,s.apply_edges(g));
        Mark m{best,{}};
        for(int k=0;k<int(sym.size());++k)
            if(sym[k].apply_edges(g)==best) m.ways.push_back(k);
        normal.emplace(g,std::move(m));
    }
}

Mask5 join(U32 a,U32 b,U16 v) {
    Mask5 out{};
    for(int i=0;i<4;++i) out[i]=U16((a>>(8*i))&255) | U16(((b>>(8*i))&255)<<8);
    out[4]=v;
    return out;
}

// For each possible distinguished axis, precompute the Q4 bit and facet side
// of every edge not in that direction. The other axes keep their relative order.
struct Piece { U32 split[2][5][2][256]{}; };
std::array<Piece,5> cuts;
void build_cuts() {
    for(int t=0;t<5;++t) for(int i=0;i<5;++i) if(i!=t) {
        int layers[16], targets[16];
        for(int x=0;x<32;++x) if(!(x&(1<<i))) {
            int site=position(x,i);
            layers[site]=(x>>t)&1;
            targets[site]=edge(4,position(x,t),i-(i>t));
        }
        for(int b=0;b<2;++b) for(int m=1;m<256;++m) {
            int pos=8*b+std::countr_zero(unsigned(m));
            for(int side=0;side<2;++side)
                cuts[t].split[side][i][b][m]=cuts[t].split[side][i][b][m&(m-1)] |
                    (layers[pos]==side ? U32(1)<<targets[pos] : 0);
        }
    }
}

void record(U32 a,U32 b,U16 v) {
    auto g=join(a,b,v);
    int least=weight(v);
    for(auto row:g) if(weight(row)<least) return;
    Key least_key{~U32(0),~U32(0),U16(65535)};
    int stabilizer=0;
    for(int t=0;t<5;++t) if(weight(g[t])==least) {
        U32 layers[2]{};
        for(int side=0;side<2;++side) for(int i=0;i<5;++i) if(i!=t) {
            const auto &table=cuts[t].split[side][i];
            layers[side] |= table[0][g[i]&255] | table[1][g[i]>>8];
        }
        for(int side=0;side<2;++side) {
            U32 base=layers[side], other=layers[1-side];
            if(weight(base)<weight(other)) continue;
            const auto &choices=normal.at(base);
            if(choices.representative>std::get<0>(least_key)) continue;
            for(int k:choices.ways) {
                Key key{choices.representative,sym[k].apply_edges(other),sym[k].apply_sites(g[t])};
                if(key<least_key){least_key=key;stabilizer=1;}
                else if(key==least_key) ++stabilizer;
            }
        }
    }
    if(!stabilizer || 3840%stabilizer) throw std::logic_error("orbit stabilizer");
    int count=3840/stabilizer;
    auto [slot,added]=solutions.emplace(least_key,count);
    if(!added && slot->second!=count) throw std::logic_error("nonconstant orbit size");
}

std::array<U16,256> expand_even, expand_odd;
std::array<std::array<int,4>,8> parity_edge, odd_index;
void setup_parity() {
    std::vector<int> evens, odds;
    for(int x=0;x<16;++x) (weight(x)%2 ? odds : evens).push_back(x);
    for(int m=1;m<256;++m) {
        int p=std::countr_zero(unsigned(m)), r=m&(m-1);
        expand_even[m]=expand_even[r] | (1<<evens[p]);
        expand_odd[m]=expand_odd[r] | (1<<odds[p]);
    }
    for(int a=0;a<8;++a) for(int i=0;i<4;++i) {
        parity_edge[a][i]=edge(4,evens[a],i);
        odd_index[a][i]=std::find(odds.begin(),odds.end(),evens[a]^(1<<i))-odds.begin();
    }
}

void crossings(U32 a,U32 b,int horizontal) {
    const int low=minimum_edges-horizontal;
    const int high=std::min(11,horizontal/4); // 5|V| <= horizontal+|V|
    if(low>high) return;
    U32 common=a&b;
    int neighbor[8]{};
    for(int p=0;p<8;++p) for(int i=0;i<4;++i)
        if(common&(U32(1)<<parity_edge[p][i])) neighbor[p]|=1<<odd_index[p][i];
    int adjacent[256]{};
    for(int e=0;e<256;++e) {
        if(e) adjacent[e]=adjacent[e&(e-1)] | neighbor[std::countr_zero(unsigned(e))];
        int odd=255^adjacent[e], even_size=weight(e);
        if(even_size>high || even_size+weight(odd)<low) continue;
        for(int o=odd;;o=(o-1)&odd) {
            int vsize=even_size+weight(o);
            if(low<=vsize && vsize<=high && horizontal+vsize<=56)
                record(a,b,expand_even[e] | expand_odd[o]);
            if(!o) break;
        }
    }
}

int main(int argc,char**argv) {
    minimum_edges=argc>1?std::atoi(argv[1]):54;
    if(minimum_edges<54 || minimum_edges>56) return 2;
    build_symmetries(); build_facets(); build_cuts(); setup_parity();
    for(int size=22;size<=24;++size) for(U32 a:family[size]) {
        if(normal.at(a).representative!=a) continue;
        for(int s=20;s<=size;++s) {
            if (size+s+std::min(11,(size+s)/4)<minimum_edges) continue;
            for (U32 b:family[s]) crossings(a,b,size+s);
        }
    }
    for(const auto &[key,orbit]:solutions) {
        const auto &[a,b,v]=key;
        auto g=join(a,b,v);
        std::cout<<weight(a)+weight(b)+weight(v)<<" ";
        for(int i=4;i>=0;--i) std::cout<<std::hex<<std::setw(4)<<std::setfill('0')<<g[i];
        std::cout<<std::dec<<" "<<orbit<<"\n";
    }
}
