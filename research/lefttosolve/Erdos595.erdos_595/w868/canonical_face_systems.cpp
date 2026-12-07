// Read the complete stdout from minimal_nonfolding_faces.cpp. Canonicalize
// each minimal 29-label, 19-face hypergraph up to arbitrary label bijections.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Partition = std::vector<Mask>;
using Face = std::array<int,3>;
using Faces = std::array<Face,19>;
using Signature = std::array<std::uint16_t,19>;
using Incidence = std::array<Mask,48>;
constexpr Mask labels = (Mask{1}<<29)-1;
constexpr Mask triples = ((Mask{1}<<19)-1)<<29;

Signature canonical(const Incidence &graph, const Faces &faces, Partition cells) {
    for (;;) {
        Partition refined;
        for (Mask cell : cells) {
            if (std::has_single_bit(cell)) { refined.push_back(cell); continue; }
            std::map<std::array<unsigned char,48>,Mask> parts;
            for (Mask rest=cell;rest;rest&=rest-1) {
                int v=std::countr_zero(rest);
                std::array<unsigned char,48> degrees{};
                for (std::size_t i=0;i<cells.size();++i) degrees[i]=std::popcount(graph[v]&cells[i]);
                parts[degrees]|=Mask{1}<<v;
            }
            for (auto &part:parts) refined.push_back(part.second);
        }
        if (refined.size()==cells.size()) break;
        cells=std::move(refined);
    }
    int chosen=-1;
    for (int i=0;i<static_cast<int>(cells.size());++i) {
        if (!(cells[i]&labels) || std::has_single_bit(cells[i])) continue;
        if (chosen<0 || std::popcount(cells[i])<std::popcount(cells[chosen])) chosen=i;
    }
    if (chosen<0) {
        std::array<int,29> mapping{};
        int count=0;
        for (Mask cell:cells) if (cell&labels) mapping[std::countr_zero(cell)]=count++;
        Signature result{};
        for (int i=0;i<19;++i) {
            Face face=faces[i];
            for (int &v:face) v=mapping[v];
            std::sort(face.begin(),face.end());
            result[i]=(face[0]<<10)|(face[1]<<5)|face[2];
        }
        std::sort(result.begin(),result.end());
        return result;
    }
    Signature best;best.fill(UINT16_MAX);
    for (Mask rest=cells[chosen];rest;rest&=rest-1) {
        Mask vertex=rest & -rest;
        Partition child=cells;
        child[chosen]=vertex;
        child.insert(child.begin()+chosen+1,cells[chosen]^vertex);
        best=std::min(best,canonical(graph,faces,std::move(child)));
    }
    return best;
}

std::vector<Face> hostFaces(const std::string &word) {
    if (word.size()!=11 || word[0]-63!=11) throw std::runtime_error("bad graph6 code");
    std::array<unsigned,11> graph{};
    int bit=0;
    for (int v=0;v<11;++v) for (int u=0;u<v;++u,++bit) {
        if ((word[1+bit/6]-63)&(32>>(bit%6))) {
            graph[u]|=1u<<v; graph[v]|=1u<<u;
        }
    }
    std::array<std::array<int,11>,11> index{};
    int next=0;
    for (int u=0;u<11;++u) for (int v=u+1;v<11;++v) {
        if (graph[u]&(1u<<v)) index[u][v]=next++;
    }
    if (next!=29) throw std::runtime_error("bad edge count");
    std::vector<Face> faces;
    for (int u=0;u<11;++u) for(int v=u+1;v<11;++v) for(int w=v+1;w<11;++w) {
        if ((graph[u]&(1u<<v)) && (graph[u]&graph[v]&(1u<<w))) {
            faces.push_back({index[u][v],index[u][w],index[v][w]});
        }
    }
    return faces;
}

int main(int argc,char **argv) {
    if (argc!=3) throw std::runtime_error("usage: canonical-face-systems previous-stdout canonical-output");
    std::ifstream file(argv[1]); std::ofstream catalogue(argv[2]);
    if (!file || !catalogue) throw std::runtime_error("cannot open input or output");
    std::map<Signature,std::map<std::string,unsigned>> classes;
    std::string line;
    unsigned total=0;
    while(std::getline(file,line)) {
        if (line.starts_with("hosts ")) break;
        std::istringstream tokens(line);
        std::string word; int ntriangles,nonfold,nminimal;
        if (!(tokens>>word>>ntriangles>>nonfold>>nminimal)) throw std::runtime_error("malformed input");
        auto host=hostFaces(word);
        if (ntriangles!=static_cast<int>(host.size())) throw std::runtime_error("face count mismatch");
        for (int i=0;i<nminimal;++i) {
            unsigned mask;
            if (!(tokens>>mask) || std::popcount(mask)!=19 || (mask>>ntriangles)!=0) throw std::runtime_error("bad face mask");
            Faces selected{}; Incidence incidence{};
            int k=0;
            for (unsigned rest=mask;rest;rest&=rest-1) {
                selected[k]=host[std::countr_zero(rest)];
                for(int v:selected[k]) {
                    incidence[v]|=Mask{1}<<(29+k);
                    incidence[29+k]|=Mask{1}<<v;
                }
                ++k;
            }
            ++classes[canonical(incidence,selected,{labels,triples})][word];
            ++total;
        }
        std::string extra;
        if (tokens>>extra) throw std::runtime_error("unread masks");
    }
    std::map<int,unsigned> multiplicities;
    for (const auto &[signature,hosts]:classes) {
        ++multiplicities[hosts.size()];
        for (unsigned packed:signature) catalogue << (packed>>10) << "," << ((packed>>5)&31) << "," << (packed&31) << " ";
        catalogue<<"|";
        for (const auto &[host,multiplicity]:hosts) catalogue<<" "<<host<<" "<<multiplicity;
        catalogue<<"\n";
    }
    std::cout<<"labelled minimal families "<<total<<", abstract types "<<classes.size()<<"\n";
    for (auto [n,k]:multiplicities) std::cout<<"types having "<<n<<" distinct ambient hosts "<<k<<"\n";
}
