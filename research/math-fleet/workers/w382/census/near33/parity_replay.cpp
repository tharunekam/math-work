#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using Word=std::uint64_t;
bool free_word(Word w,unsigned n){
    for(unsigned d=1;3*d<n;++d)
        if(w&(w>>d)&(w>>(2*d))&(w>>(3*d)))return false;
    return true;
}
std::array<std::vector<Word>,18> parity_rows(unsigned n,unsigned p){
    std::array<std::vector<Word>,18> groups;
    for(Word w=0;w<(Word(1)<<n);++w){
        auto k=std::popcount(w);
        if(!free_word(w,n))continue;
        Word physical=0;
        for(unsigned j=0;j<n;++j)if((w>>j)&1)physical|=Word(1)<<(2*j+p);
        groups[k].push_back(physical);
    }
    return groups;
}
int main(int argc,char** argv){
    if(argc!=3)throw std::runtime_error("supply cardinality and sorted TSV census");
    auto k=std::stoul(argv[1]);if(k!=18&&k!=19)throw std::runtime_error("cardinality");
    const auto even=parity_rows(17,0),odd=parity_rows(16,1);
    std::set<Word> seen;std::uint64_t candidates=0;
    for(unsigned i=0;i<18;++i){
        if(i>k||k-i>=18)continue;
        for(auto x:even[i])for(auto y:odd[k-i]){
            ++candidates;
            if(free_word(x|y,33))seen.insert(x|y);
        }
    }
    std::ifstream f(argv[2]);if(!f)throw std::runtime_error("census");
    for(auto want:seen){Word actual;if(!(f>>actual)||actual!=want)throw std::runtime_error("different board");}
    Word extra;if(f>>extra)throw std::runtime_error("extra board");
    std::cout<<"cardinality "<<k<<" checked parity pairs "<<candidates<<" exact matches "<<seen.size()<<'\n';
}
