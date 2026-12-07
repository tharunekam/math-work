// Independently certify each maximum by a disjoint packing and bounded transversal enumeration.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Word = std::uint64_t;
using Board = unsigned __int128;
using Bits = std::uint32_t;
using Pair = std::pair<Word,Word>;

Board decimal(const std::string& s) {
    Board value=0;
    for(char c:s) {
        if(c<'0' || c>'9' || value>=(Board(1)<<100))throw std::runtime_error("bad decimal mask");
        value=value*10+unsigned(c-'0');
    }
    return value;
}
struct Checks {
    std::vector<std::array<unsigned,4>> edges,packing;
    std::array<Bits,90> incident{};
    Word configurations=0;
    bool extra(Bits remaining,unsigned budget) {
        if(!remaining)return true;
        if(!budget)return false;
        for(unsigned i:edges[std::countr_zero(remaining)])
            if(extra(remaining&~incident[i],budget-1))return true;
        return false;
    }
    bool possible(Bits outstanding,unsigned block,unsigned spare) {
        if(block==packing.size()){++configurations;return extra(outstanding,spare);}
        for(unsigned i:packing[block])
            if(possible(outstanding&~incident[i],block+1,spare))return true;
        return false;
    }
};
int main(int argc,char** argv) {
    if(argc!=3)throw std::runtime_error("expected original domain and subboard data");
    std::ifstream source(argv[1]), table(argv[2]);
    if(!source||!table)throw std::runtime_error("input not found");
    std::set<Pair> domain,seen;
    Word l,r; unsigned a,d;
    while(source>>l>>r>>a>>d)domain.emplace(l,r);
    if(!source.eof() || domain.size()!=4433)throw std::runtime_error("incorrect original domain");
    unsigned optimum;std::string cutString;Bits packing;
    Word configurations=0;std::map<unsigned,unsigned> histogram;std::set<Board> best;
    while(table>>l>>r>>optimum>>cutString>>packing) {
        if(!domain.contains({l,r})||!seen.emplace(l,r).second)throw std::runtime_error("unexpected row");
        Board board=0,cut=decimal(cutString);
        for(unsigned i=0;i<45;++i){
            if(l>>i&1)board|=Board(1)<<i;
            if(r>>i&1)board|=Board(1)<<(89-i);
        }
        if((cut&~board)!=0)throw std::runtime_error("removed point outside board");
        unsigned deleted=std::popcount(Word(cut))+std::popcount(Word(cut>>64));
        if(optimum+deleted!=42)throw std::runtime_error("wrong size");
        Checks test;std::vector<std::pair<unsigned,unsigned>> steps;
        for(unsigned x=0;x<90;++x)if(board>>x&1)
            for(unsigned y=x+1; y<90 && 3*(y-x)+x<90;++y)if(board>>y&1) {
                unsigned s=y-x;
                if((board>>(x+2*s)&1) && (board>>(x+3*s)&1))steps.emplace_back(s,x);
            }
        std::sort(steps.begin(),steps.end());
        if(steps.size()>=32 || (packing>>steps.size()))throw std::runtime_error("invalid packing");
        Board used=0;
        for(auto [step,start]:steps){
            std::array<unsigned,4> row={start,start+step,start+2*step,start+3*step};
            Bits bit=Bits(1)<<test.edges.size();test.edges.push_back(row);Board edge=0;
            for(unsigned i:row){edge|=Board(1)<<i;test.incident[i]|=bit;}
            if(!(edge&cut))throw std::runtime_error("chosen subboard contains a progression");
            if(packing&bit){
                if(edge&used)throw std::runtime_error("overlapping packing");
                test.packing.push_back(row);used|=edge;
            }
        }
        unsigned packed=test.packing.size();
        if(packed>deleted)throw std::runtime_error("inconsistent witnesses");
        if(packed<deleted && test.possible((Bits(1)<<steps.size())-1,0,deleted-1-packed))
            throw std::runtime_error("a larger free subboard exists");
        configurations+=test.configurations;++histogram[optimum];
        if(optimum==40)best.insert(board^cut);
    }
    if(!table.eof()||seen!=domain)throw std::runtime_error("truncated input");
    for(auto [size,n]:histogram)std::cout<<"maximum "<<size<<" boards "<<n<<'\n';
    std::cout<<"verified "<<seen.size()<<" explicit_40 "<<best.size()<<" packing_choices "<<configurations<<'\n';
}
