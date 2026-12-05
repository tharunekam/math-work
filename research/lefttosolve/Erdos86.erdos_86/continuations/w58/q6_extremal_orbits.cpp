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

#include "q6_geometry.hpp"

using cube6::Graph;
using cube6::Histogram;
using cube6::U32;
using cube6::faces;
using cube6::parse;
using cube6::retained;

struct Class { int labels; Histogram occupancy; std::array<int,7> degrees; std::array<int,6> directions; };
std::pair<Graph,int> remove_orbit(const Graph& g, std::set<Graph>& unseen) {
    Graph best=g;
    int stabilizer=0;
    cube6::for_each_image(g, [&](const Graph& image) {
        unseen.erase(image);
        if(image==g) ++stabilizer;
        if(std::lexicographical_compare(image.rbegin(),image.rend(),best.rbegin(),best.rend()))
            best=image;
    });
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
        cube6::translations();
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
