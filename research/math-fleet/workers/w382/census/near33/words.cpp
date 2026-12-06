#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using Word=std::uint64_t;
constexpr std::array<unsigned,34> caps={0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18,19};
std::uint64_t visits=0;
std::vector<Word> rows;
void visit(unsigned i,unsigned need,Word word,Word bans){
    ++visits;
    if(need==0){rows.push_back(word);return;}
    if(i>=33||caps[33-i]<need)return;
    Word candidates=(((Word(1)<<33)-1)^((Word(1)<<i)-1))&~bans;
    if(std::popcount(candidates)<need)return;
    visit(i+1,need,word,bans);
    if((bans>>i)&1)return;
    Word next=bans;
    for(unsigned d=1;2*d<=i && i+d<33;++d){
        if(((word>>(i-d))&(word>>(i-2*d))&1)!=0)next|=Word(1)<<(i+d);
    }
    visit(i+1,need-1,word|(Word(1)<<i),next);
}
int main(int argc,char** argv){
    if(argc!=3)throw std::runtime_error("supply cardinality and output file");
    const unsigned k=std::stoul(argv[1]);
    if(k>19)throw std::runtime_error("unsupported cardinality");
    visit(0,k,0,0);
    std::sort(rows.begin(),rows.end());
    std::ofstream file(argv[2]);
    if(!file)throw std::runtime_error("could not open output");
    for(auto w:rows){
        if(std::popcount(w)!=k)throw std::runtime_error("population");
        for(unsigned d=1;3*d<33;++d)if(w&(w>>d)&(w>>(2*d))&(w>>(3*d)))throw std::runtime_error("4-AP");
        file<<w<<'\n';
    }
    std::cout<<"cardinality "<<k<<" nodes "<<visits<<" boards "<<rows.size()<<'\n';
}
