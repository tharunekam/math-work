// Classify a complete list of six-cubes marked by a least direction, up to Aut(Q6).
// Input lines: lower Q5 hex mask, upper Q5 hex mask, hexadecimal crossing-site mask.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Graph = std::array<std::uint32_t,6>;
using U32 = std::uint32_t;
using Histogram = std::array<int,5>;

int site(int x,int i) { return (x&((1<<i)-1)) + ((x>>(i+1))<<i); }
int vertex(int k,int i) { return (k&((1<<i)-1)) + ((k>>i)<<(i+1)); }
bool retained(const Graph&g,int x,int i) { return (g[i]>>site(x,i))&1u; }

Graph parse(const std::string& a, const std::string& b, const std::string& c) {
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

Histogram faces(const Graph&g) {
    Histogram count{};
    for(int i=0;i<6;++i) for(int j=i+1;j<6;++j) for(int x=0;x<64;++x)
        if(!(x&((1<<i)|(1<<j)))) {
            int value=retained(g,x,i)+retained(g,x^(1<<j),i)
                    +retained(g,x,j)+retained(g,x^(1<<i),j);
            ++count[value];
        }
    return count;
}

U32 translate_table[32][4][256]{};
void translations() {
    for(int t=0;t<32;++t) for(int block=0;block<4;++block) for(unsigned m=1;m<256;++m) {
        int k=8*block+std::countr_zero(m);
        translate_table[t][block][m]=translate_table[t][block][m&(m-1)] | (U32(1)<<(k^t));
    }
}
U32 flip_row(U32 row,int offset) {
    const auto &t=translate_table[offset];
    return t[0][row&255] | t[1][(row>>8)&255] | t[2][(row>>16)&255] | t[3][row>>24];
}

struct Class { int labels; Histogram occupancy; std::array<int,7> degrees; std::array<int,6> directions; };
std::pair<Graph,int> remove_orbit(const Graph& g, std::set<Graph>& unseen) {
    Graph best=g;
    int stabilizer=0;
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
            unseen.erase(image);
            if(image==g) ++stabilizer;
            if(std::lexicographical_compare(image.rbegin(),image.rend(),best.rbegin(),best.rend()))
                best=image;
        }
    } while(std::next_permutation(p.begin(),p.end()));
    if(!stabilizer || 46080%stabilizer) throw std::logic_error("nonintegral orbit");
    return {best,46080/stabilizer};
}

int main(int argc,char **argv) {
    try {
        if(argc!=2) throw std::runtime_error("usage: q6_extremal_orbits list-of-triples");
        std::ifstream input(argv[1]);
        if(!input) throw std::runtime_error("missing catalogue");
        std::set<Graph> unseen;
        std::string line;
        while(std::getline(input,line)) {
            if(line.empty() || line[0]=='#') continue;
            std::istringstream in(line);
            std::string a,b,c,extra;
            if(!(in>>a>>b>>c) || (in>>extra)) throw std::runtime_error("bad triple");
            Graph g=parse(a,b,c);
            int count=0;
            for(U32 row:g) count+=std::popcount(row);
            auto occ=faces(g);
            if(count!=132 || occ[4] || occ[0]) throw std::logic_error("invalid extremal graph");
            unseen.insert(g);
        }
        if(unseen.empty()) throw std::runtime_error("empty input");
        auto marked=unseen.size();
        translations();
        std::map<std::string,Class> entries;
        long long total=0;
        while(!unseen.empty()) {
            Graph g=*unseen.begin();
            auto [rep,labels]=remove_orbit(g,unseen);
            Class c{labels,faces(rep),{},{}};
            for(int x=0;x<64;++x) {
                int degree=0;
                for(int i=0;i<6;++i) degree+=retained(rep,x,i);
                ++c.degrees[degree];
            }
            for(int i=0;i<6;++i) c.directions[i]=std::popcount(rep[i]);
            std::sort(c.directions.begin(),c.directions.end());
            std::ostringstream mask;
            for(auto j=rep.rbegin();j!=rep.rend();++j)
                mask<<std::hex<<std::setfill('0')<<std::setw(8)<<*j;
            if(!entries.emplace(mask.str(),c).second) throw std::logic_error("duplicate orbit");
            total+=labels;
        }
        std::cout<<"# Q6 132-edge classes: canonical mask, orbit size, face counts 0..4, degree counts 0..6, sorted directional counts\n";
        for(const auto &[mask,c]:entries) {
            std::cout<<mask<<" "<<c.labels;
            for(auto a:c.occupancy) std::cout<<" "<<a;
            for(auto a:c.degrees) std::cout<<" "<<a;
            for(auto a:c.directions) std::cout<<" "<<a;
            std::cout<<"\n";
        }
        std::cerr<<"distinct input masks "<<marked<<", Q6 orbits "<<entries.size()
                 <<", labelled graphs "<<total<<"\n";
    } catch(const std::exception& e) { std::cerr<<e.what()<<"\n"; return 1; }
}
