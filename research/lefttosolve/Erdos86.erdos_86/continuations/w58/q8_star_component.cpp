// Exact breadth-first exploration of fixed-size star replacements in Q8.
// Starting edge mask is hexadecimal, axis-major, first edge at bit zero.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Graph=std::array<std::uint64_t,16>;
struct Hash {
    std::size_t operator()(const Graph& g) const noexcept {
        std::size_t h=0;
        for(auto w:g) h ^= w+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);
        return h;
    }
};
struct Pair { int far_i,far_j; unsigned bit; };
std::array<std::array<int,8>,256> incident;
std::array<std::array<Pair,28>,256> opposite;
std::array<unsigned,256> internal;
std::array<std::vector<int>,9> levels;
void geometry() {
    for(int x=0;x<256;++x) for(int i=0;i<8;++i)
        incident[x][i]=128*i+(x&((1<<i)-1))+((x>>(i+1))<<i);
    int k=0;
    for(int i=0;i<8;++i) for(int j=i+1;j<8;++j,++k) {
        for(int x=0;x<256;++x) opposite[x][k]={incident[x^(1<<j)][i],incident[x^(1<<i)][j],1u<<k};
        for(int p=0;p<256;++p) if((p&(1<<i)) && (p&(1<<j))) internal[p]|=1u<<k;
    }
    for(unsigned p=0;p<256;++p) levels[std::popcount(p)].push_back(p);
}
bool present(const Graph&g,int e) { return (g[e/64]>>(e%64))&1; }
Graph update(Graph g,int x,int delta) {
    while(delta) {
        int i=std::countr_zero(unsigned(delta)),e=incident[x][i];
        g[e/64]^=std::uint64_t(1)<<(e%64);
        delta &= delta-1;
    }
    return g;
}
std::string encode(const Graph&g) {
    std::string s(256,'0');
    for(int i=0;i<256;++i) s[255-i]="0123456789abcdef"[(g[i/16]>>(4*(i%16)))&15];
    return s;
}
void verify(const Graph&g,int expected) {
    int e=0;
    for(auto word:g) e+=std::popcount(word);
    if(e!=expected) throw std::logic_error("edge count");
    for(int x=0;x<256;++x) for(int i=0;i<8;++i) for(int j=i+1;j<8;++j)
        if(!(x&((1<<i)|(1<<j))) && present(g,incident[x][i]) && present(g,incident[x][j]) &&
            present(g,incident[x^(1<<i)][j]) && present(g,incident[x^(1<<j)][i]))
            throw std::logic_error("full square");
}
int main(int argc,char**argv) {
    try {
        if(argc<3 || argc>6) throw std::runtime_error("usage: q8_stars initial-hex maximum-states [closed-component-output | --gains output [cap] | --trace next-size-target]");
        bool collect=argc>=5 && std::string(argv[3])=="--gains";
        bool trace=argc==5 && std::string(argv[3])=="--trace";
        if(argc>=5 && !collect && !trace) throw std::runtime_error("unknown option");
        std::string input=argv[1]; std::size_t budget=std::stoull(argv[2]);
        if(!budget) throw std::runtime_error("zero budget");
        std::vector<std::string> encoded;
        if(input.size()==256 && input.find_first_not_of("0123456789abcdefABCDEF")==std::string::npos)
            encoded.push_back(input);
        else {
            std::ifstream file(input);
            if(!file) throw std::runtime_error("could not open input masks");
            std::string line;
            while(file>>line) encoded.push_back(line);
        }
        if(encoded.empty()) throw std::runtime_error("empty seeds");
        geometry();
        std::unordered_set<Graph,Hash> seen;
        std::vector<Graph> queue;
        int initial=-1;
        for(const auto& mask:encoded) {
            if(mask.size()!=256 || mask.find_first_not_of("0123456789abcdefABCDEF")!=std::string::npos)
                throw std::runtime_error("invalid hexadecimal seed");
            Graph g{};
            for(int j=0;j<16;++j) g[j]=std::stoull(mask.substr(16*(15-j),16),nullptr,16);
            if(initial<0) { initial=0; for(auto w:g) initial+=std::popcount(w); }
            verify(g,initial);
            if(seen.insert(g).second) queue.push_back(g);
        }
        std::vector<std::size_t> predecessor;
        if(trace) predecessor.assign(queue.size(),std::size_t(-1));
        std::unordered_set<Graph,Hash> gains;
        unsigned long long neutral=0;
        std::size_t done=0;
        for(;done<queue.size() && done<budget;++done) {
            Graph g=queue[done];
            for(int x=0;x<256;++x) {
                unsigned conflicts=0;
                for(auto [a,b,bit]:opposite[x]) if(present(g,a)&&present(g,b)) conflicts|=bit;
                int old=0;
                for(int i=0;i<8;++i) if(present(g,incident[x][i])) old |= 1<<i;
                if(internal[old]&conflicts) throw std::logic_error("input star");
                int degree=std::popcount(unsigned(old));
                if(degree<8) for(int p:levels[degree+1]) if(!(internal[p]&conflicts)) {
                    Graph h=update(g,x,old^p);
                    if(collect) { gains.insert(h); continue; }
                    if(trace && encode(h)!=argv[4]) continue;
                    verify(h,initial+1);
                    if(trace) {
                        std::vector<Graph> path{h};
                        for(auto u=done;u!=std::size_t(-1);u=predecessor.at(u)) path.push_back(queue.at(u));
                        std::reverse(path.begin(),path.end());
                        for(const auto& step:path) std::cout<<encode(step)<<'\n';
                        return 0;
                    }
                    std::cout<<"FOUND "<<initial+1<<" at state "<<done<<", vertex "<<x<<"\n"<<encode(h)<<"\n";
                    return 0;
                }
                for(int p:levels[degree]) if(p!=old && !(internal[p]&conflicts)) {
                    ++neutral;
                    Graph h=update(g,x,old^p);
                    if(seen.insert(h).second) {
                        queue.push_back(h);
                        if(trace) predecessor.push_back(done);
                    }
                }
            }
        }
        if(trace) throw std::runtime_error("target not reached within search bound");
        if(collect) {
            std::vector<std::string> ordered;
            for(const auto& g:gains) { verify(g,initial+1); ordered.push_back(encode(g)); }
            std::sort(ordered.begin(),ordered.end());
            std::size_t available=ordered.size();
            if(argc==6) ordered.resize(std::min<std::size_t>(ordered.size(),std::stoull(argv[5])));
            std::ofstream out(argv[4]);
            for(const auto& g:ordered) out<<g<<'\n';
            out.close();
            if(!out) throw std::runtime_error("writing gains");
            std::cout<<"distinct improved graphs "<<available<<", saved "<<ordered.size()<<'\n';
        }
        if(argc==4 && done==queue.size()) {
            std::vector<std::string> masks;
            for(const auto& g:queue) { verify(g,initial); masks.push_back(encode(g)); }
            std::sort(masks.begin(),masks.end());
            std::ofstream out(argv[3]);
            for(const auto& s:masks) out<<s<<'\n';
            out.close();
            if(!out) throw std::runtime_error("writing closed component");
        }
        std::cout<<"processed "<<done<<", discovered "<<queue.size()<<", neutral labelled moves "<<neutral
                 <<", closed "<<(done==queue.size()?"yes":"no")<<"\n";
    } catch(const std::exception& e) { std::cerr<<e.what()<<"\n";return 1; }
}
