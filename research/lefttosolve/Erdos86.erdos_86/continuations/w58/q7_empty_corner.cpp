// Upper tests on the two 132-edge facets forced by a hypothetical
// 23-empty 304-edge Q7. The common Q5 is normalized before matching.
#include "q6_geometry.hpp"
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>

using Small = std::array<std::uint16_t,5>;
using Sites = std::uint32_t;
using Count = std::uint64_t;
using cube6::site;
using cube6::vertex;

struct Corner {
    Small other;
    Sites rungs;
    bool operator<(const Corner& q) const {
        return std::tie(other,rungs) < std::tie(q.other,q.rungs);
    }
};

std::uint16_t table16[16][2][256]{};
void init() {
    cube6::translations();
    for(int shift=0;shift<16;++shift) for(int block=0;block<2;++block)
        for(unsigned mask=1;mask<256;++mask) {
            int x=8*block+std::countr_zero(mask);
            table16[shift][block][mask]=table16[shift][block][mask&(mask-1)] | (1u<<(x^shift));
        }
}
Small translated(const Small& g,int shift) {
    Small image;
    for(int i=0;i<5;++i) {
        const auto& l=table16[site(shift,i)];
        image[i]=l[0][g[i]&255] | l[1][g[i]>>8];
    }
    return image;
}
int size(const Small& g) {
    int n=0;
    for(auto x:g) n+=std::popcount(x);
    return n;
}
Small permuted(const Small& g,const std::array<int,5>& p,const std::array<int,32>& image) {
    Small result{};
    for(int d=0;d<5;++d) for(unsigned w=g[d];w;w&=w-1) {
        int x=vertex(std::countr_zero(w),d);
        result[p[d]]|=1u<<site(image[x],p[d]);
    }
    return result;
}

std::map<Small,std::set<Corner>> groups;
void add_corner(const Small& shared,const Small& other,Sites rungs) {
    Small best; best.fill(65535);
    std::set<Corner> tied;
    std::array<int,5> p{0,1,2,3,4};
    do {
        std::array<int,32> image{};
        for(unsigned x=1;x<32;++x)
            image[x]=image[x&(x-1)] | (1<<p[std::countr_zero(x)]);
        Small bottom=permuted(shared,p,image), side=permuted(other,p,image);
        Sites vertical=0;
        for(Sites v=rungs;v;v&=v-1) vertical|=Sites(1)<<image[std::countr_zero(v)];
        for(int t=0;t<32;++t) {
            Small g=translated(bottom,t);
            if(g>best) continue;
            if(g<best) { best=g; tied.clear(); }
            tied.insert({translated(side,t),cube6::flip_row(vertical,t)});
        }
    } while(std::next_permutation(p.begin(),p.end()));
    groups[best].insert(tied.begin(),tied.end());
}

std::array<Sites,32> missing_neighbors(const Small& g) {
    std::array<Sites,32> adjacent{};
    for(int x=0;x<32;++x) for(int d=0;d<5;++d)
        if(!((g[d]>>site(x,d))&1)) adjacent[x]|=Sites(1)<<(x^(1<<d));
    return adjacent;
}
int within(const std::array<Sites,32>& adjacent,Sites selected) {
    int total=0;
    for(Sites s=selected;s;s&=s-1) total+=std::popcount(adjacent[std::countr_zero(s)] & selected);
    return total/2;
}

struct SearchRecord {
    Count quotas = 0;
    int largest = 0;
};

struct Search {
    Count pairs = 0, degreeCompatible = 0, patterns = 0, testedPairs = 0;
    std::map<std::pair<int,int>,SearchRecord> rows;
};

void testLowerSites(const Corner& a, const Corner& b,
                    const std::array<Sites,32>& missingA,
                    const std::array<Sites,32>& missingB, Search& search) {
    Sites jointlyAbsent=~(a.rungs|b.rungs), jointlyPresent=a.rungs&b.rungs;
    int h=std::popcount(jointlyAbsent), n=std::popcount(jointlyPresent);
    if(h<3 || h>6) return;
    ++search.testedPairs;
    for(Sites empty=jointlyAbsent;empty;empty=(empty-1)&jointlyAbsent) {
        int t=std::popcount(empty);
        if(t!=3 && t!=4) continue;
        int extras=12-2*t-h;
        if(extras<0) continue;
        ++search.patterns;
        int countA=std::popcount(a.rungs)-10, countB=std::popcount(b.rungs)-10;
        int centerA=within(missingA,empty), centerB=within(missingB,empty);
        std::vector<int> scoresA, scoresB, differences;
        int baseJoint=0;
        for(Sites s=jointlyPresent;s;s&=s-1) {
            int x=std::countr_zero(s);
            int u=std::popcount(missingA[x]&jointlyPresent)+2*std::popcount(missingA[x]&empty);
            int v=std::popcount(missingB[x]&jointlyPresent)+2*std::popcount(missingB[x]&empty);
            scoresA.push_back(u);
            scoresB.push_back(v);
            differences.push_back(u-v);
            baseJoint+=v;
        }
        std::sort(scoresA.rbegin(),scoresA.rend());
        std::sort(scoresB.rbegin(),scoresB.rend());
        std::sort(differences.rbegin(),differences.rend());
        for(int extraA=0;extraA<=extras;++extraA) {
            int extraB=extras-extraA, k=countA-t-extraA;
            if(k<0 || k>n || n-k!=countB-t-extraB) continue;
            int sumA=0, sumB=0, sumJoint=baseJoint;
            for(int j=0;j<k;++j) { sumA+=scoresA[j]; sumJoint+=differences[j]; }
            for(int j=0;j<n-k;++j) sumB+=scoresB[j];
            int upperA=centerA+sumA/2+3*extraA;
            int upperB=centerB+sumB/2+3*extraB;
            int upperSum=centerA+centerB+sumJoint/2+3*extras;
            auto &row=search.rows[{t,h}];
            ++row.quotas;
            row.largest=std::max(row.largest,std::min({upperA,upperB,upperSum/2}));
        }
    }
}

int main(int argc,char** argv) {
    if(argc!=2) return 2;
    std::ifstream in(argv[1]);
    if(!in) return 2;
    init();
    std::string line;
    int inputCount=0;
    while(std::getline(in,line)) {
        if(line.empty() || line[0]=='#') continue;
        std::istringstream input(line);
        std::string mask;
        input>>mask;
        if(mask.size()!=48) throw std::runtime_error("bad Q6 mask");
        cube6::Graph g;
        for(int i=0;i<6;++i) g[i]=std::stoul(mask.substr(8*(5-i),8),nullptr,16);
        ++inputCount;
        for(int axis=0;axis<6;++axis) {
            Small layers[2]{};
            for(int i=0;i<6;++i) if(i!=axis) for(Sites u=g[i];u;u&=u-1) {
                int x=vertex(std::countr_zero(u),i), d=i-(i>axis);
                layers[(x>>axis)&1][d]|=1u<<site(site(x,axis),d);
            }
            for(int side=0;side<2;++side) add_corner(layers[side],layers[1-side],g[axis]);
        }
    }
    if(inputCount!=122) throw std::runtime_error("incomplete class count");
    Count representations=0;
    Search search;
    for(const auto& [shared,corners]:groups) {
        std::vector<Corner> v(corners.begin(),corners.end());
        representations+=v.size();
        std::vector<std::array<Sites,32>> nb;
        for(const auto& c:v) {
            auto adj=missing_neighbors(c.other);
            for(auto row:adj) if(std::popcount(row)>3)
                throw std::runtime_error("degree-three bound on missing edges fails");
            nb.push_back(adj);
        }
        for(std::size_t i=0;i<v.size();++i) for(std::size_t j=0;j<=i;++j) {
            ++search.pairs;
            const auto& a=v[i];
            const auto& b=v[j];
            int fourth=220-size(shared)-size(a.other)-size(b.other);
            if(fourth<0 || fourth>56) continue;
            bool possible=true;
            for(int d=0;d<5;++d) {
                int w=44-std::popcount(shared[d])-std::popcount(a.other[d])-std::popcount(b.other[d]);
                if(w<0 || w>16) possible=false;
            }
            if(!possible) continue;
            ++search.degreeCompatible;
            // Lower rungs parallel to a.rungs abut b.other across the corner.
            testLowerSites(a,b,nb[j],nb[i],search);
        }
    }
    std::cout<<"Q6 classes "<<inputCount<<" shared Q5 classes "<<groups.size()
             <<" normalized marked facets "<<representations<<"\n";
    std::cout<<"aligned pairs "<<search.pairs<<" compatible fourth-facet degrees "
             <<search.degreeCompatible<<" eligible common-absence counts "<<search.testedPairs
             <<" designated empty subsets "<<search.patterns<<"\n";
    for(auto [key,row]:search.rows) {
        auto [t,h]=key;
        std::cout<<"light-pair empties "<<t<<" jointly absent upper rungs "<<h
                 <<" quota cases "<<row.quotas<<" upper on smaller transverse count "
                 <<row.largest<<"\n";
        if(row.largest >= 13-t) throw std::runtime_error("23-empty case remains");
    }
    std::cout<<"No 304-edge square-free seven-cube with 23 or more empty squares.\n";
}
