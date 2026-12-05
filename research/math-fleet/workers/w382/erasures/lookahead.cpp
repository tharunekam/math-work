#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
constexpr unsigned width = 45;
constexpr Mask full = (Mask{1}<<width)-1;
constexpr unsigned block = 15;
constexpr unsigned block_mask=(1U<<block)-1;

struct Completion { Mask earlier, forbidden; };

class Enumeration {
public:
    explicit Enumeration(unsigned population) : goal(population) {
        for (unsigned x=0;x<(1U<<block);++x) {
            bool legal=true;
            for (unsigned d=1;3*d<block;++d) {
                if (x&(x>>d)&(x>>(2*d))&(x>>(3*d))) {legal=false;break;}
            }
            limit[x]=legal?std::popcount(x):0;
        }
        // The binary subset transform computes the true independence number of every induced block.
        for (unsigned i=0;i<block;++i) {
            unsigned b=1U<<i;
            for (unsigned m=0;m<=block_mask;++m)
                if (m&b) limit[m]=std::max(limit[m],limit[m^b]);
        }
        for (unsigned x=0;x<width;++x) {
            for (unsigned d=1;2*d<=x && x+d<width;++d)
                triples[x].push_back({(Mask{1}<<(x-d))|(Mask{1}<<(x-2*d)),Mask{1}<<(x+d)});
        }
    }

    void search(bool keep) {
        save=keep;
        visit(0,full,goal);
    }
    std::vector<Mask> masks;
    std::uint64_t visited=0,answers=0,hits=0;
private:
    unsigned goal;
    bool save=false;
    std::array<unsigned char,1U<<block> limit{};
    std::array<std::vector<Completion>,width> triples;

    unsigned partition(Mask allowed,unsigned lead) const {
        unsigned bound=0;
        if (lead) {
            bound=limit[allowed&((1U<<lead)-1)];
            allowed>>=lead;
        }
        while (allowed) {
            bound+=limit[allowed&block_mask];
            allowed>>=block;
        }
        return bound;
    }

    void visit(Mask selected,Mask available,unsigned need) {
        ++visited;
        if (need==0) {++answers;if(save)masks.push_back(selected);return;}
        if (static_cast<unsigned>(std::popcount(available))<need) return;
        const unsigned i=std::countr_zero(available);
        Mask allowed=available>>i;
        if (partition(allowed,0)<need || partition(allowed,5)<need || partition(allowed,10)<need) {
            ++hits;
            return;
        }
        const Mask b=Mask{1}<<i;
        available^=b;
        Mask on=available;
        for (const auto& triple:triples[i])
            if ((selected&triple.earlier)==triple.earlier) on&=~triple.forbidden;
        visit(selected|b,on,need-1);
        visit(selected,available,need);
    }
};
int main(int argc,char**argv) {
    if (argc!=3) return 2;
    int k=std::stoi(argv[1]);
    if (k<1||k>45) return 2;
    bool save=std::string(argv[2])!="-";
    Enumeration enumeration(k);
    enumeration.search(save);
    std::cerr<<"{\"population\":"<<k<<",\"masks\":"<<enumeration.answers<<",\"visited\":"<<enumeration.visited
             <<",\"blocked_by_physical_subintervals\":"<<enumeration.hits<<"}\n";
    if (save) {
        std::sort(enumeration.masks.begin(),enumeration.masks.end());
        std::ofstream f(argv[2],std::ios::binary);
        for (Mask m:enumeration.masks)
            for (unsigned j=0;j<8;++j) f.put(static_cast<char>((m>>(8*j))&255));
        if (!f) throw std::runtime_error("could not write sorted catalogue");
    }
}
