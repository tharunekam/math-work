// Compute the minimum number of edge changes to a six-cube maximizer.
// Input consists of 131-edge graphs marked by a least axis, plus complete
// representatives of the 132-edge optima. Prints one distance per input.
#include "q6_geometry.hpp"
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <unordered_map>
#include <vector>

namespace {

using cube6::Graph;
using cube6::U32;

int distance(const Graph& a,const Graph& b) {
    int count=0;
    for(int i=0;i<6;++i) count+=std::popcount(a[i]^b[i]);
    return count;
}

Graph read_hex_mask(const std::string& mask) {
    if(mask.size()!=48) throw std::runtime_error("invalid 192-bit mask");
    Graph graph;
    for(int i=0;i<6;++i) graph[i]=std::stoul(mask.substr(8*(5-i),8),nullptr,16);
    return graph;
}

std::string encode(const Graph& g) {
    const char* digit="0123456789abcdef";
    std::string s(48,'0');
    for(int i=0;i<6;++i) for(int j=0;j<8;++j)
        s[47-(8*i+j)]=digit[(g[i]>>(4*j))&15];
    return s;
}

struct Entry {
    Graph input{};
    Graph witness{};
    int best=193;
    void visit(const Graph& target) {
        int d=distance(input,target);
        if(d<best) { best=d; witness=target; }
    }
};

std::vector<Graph> read_targets(const std::string& path) {
    std::ifstream file(path);
    if(!file) throw std::runtime_error("cannot open target catalogue");
    std::vector<Graph> targets;
    std::string line;
    while(std::getline(file,line)) {
        if(line.empty() || line[0]=='#') continue;
        std::istringstream row(line);
        std::string mask;
        row>>mask;
        targets.push_back(read_hex_mask(mask));
    }
    if(targets.size()!=122) throw std::runtime_error("expected complete optimizer classes");
    return targets;
}
}

int main(int argc,char**argv) {
    try {
        if(argc!=3) throw std::runtime_error("usage: q6_edit_distance empty131-triples extremal-classes");
        auto targets=read_targets(argv[2]);
        std::ifstream file(argv[1]);
        if(!file) throw std::runtime_error("cannot open 131-edge inputs");
        std::vector<Entry> entries;
        std::array<std::unordered_map<U32,std::vector<int>>,6> blocks;
        std::string a,b,t;
        while(file>>a>>b>>t) {
            Graph g=cube6::parse(a,b,t);
            auto occ=cube6::faces(g);
            int count=0;
            for(U32 row:g) count+=std::popcount(row);
            if(count!=131 || !occ[0] || occ[4]) throw std::runtime_error("invalid near-maximizer");
            int id=static_cast<int>(entries.size());
            entries.push_back({g});
            for(int i=0;i<6;++i) blocks[i][g[i]].push_back(id);
        }
        if(!file.eof() || entries.empty()) throw std::runtime_error("invalid or empty input");
        cube6::translations();
        for(const auto& base:targets) cube6::for_each_image(base,[&](const Graph& image) {
            for(int i=0;i<6;++i) {
                auto bucket=blocks[i].find(image[i]);
                if(bucket==blocks[i].end()) continue;
                for(int id:bucket->second) if(entries[id].best>1) entries[id].visit(image);
            }
        });
        // Every optimum within five changes shares at least one of the six
        // complete directional masks. For larger distances use all targets.
        std::vector<int> far;
        for(int i=0;i<static_cast<int>(entries.size());++i) if(entries[i].best>5) far.push_back(i);
        if(!far.empty()) for(const auto& base:targets) cube6::for_each_image(base,[&](const Graph& image) {
            for(int id:far) entries[id].visit(image);
        });
        std::cerr<<"inputs "<<entries.size()<<", full-search fallback "<<far.size()<<"\n";
        for(const auto& e:entries) {
            if(e.best==193 || e.best%2!=1 || distance(e.input,e.witness)!=e.best)
                throw std::logic_error("invalid edit distance");
            std::cout<<encode(e.input)<<" "<<e.best<<" "<<encode(e.witness)<<"\n";
        }
    } catch(const std::exception& e) {std::cerr<<e.what()<<"\n"; return 1;}
}
