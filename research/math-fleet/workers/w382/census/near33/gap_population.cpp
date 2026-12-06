#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using Word=std::uint64_t;
int main(int argc,char** argv){
    if(argc!=17) throw std::runtime_error("expected eight file and initial word pairs");
    constexpr Word mask=(Word(1)<<33)-1;
    std::size_t counts[13]={},unions[13]={};
    std::size_t sparse=0;
    std::size_t total=0,occurrences=0;
    for(int field=1;field<argc;field+=2){
        std::ifstream part(argv[field],std::ios::binary);
        if(!part)throw std::runtime_error("missing chunk");
        Word word=std::stoull(argv[field+1]),delta=0;unsigned shift=0;
        char c;
        while(part.get(c)){
            auto v=static_cast<unsigned char>(c);
            delta|=Word(v&127)<<shift;
            if(v&128){shift+=7;continue;}
            word+=delta;delta=0;shift=0;++total;
            if(std::popcount(word)!=21)throw std::runtime_error("wrong population");
            if(std::popcount(word&4095)<=3)++sparse;
            bool found=false;
            for(int gap=0;gap<13;++gap){
                int a=12-gap;
                if(std::popcount((word>>a)&mask)>=18){++counts[gap];found=true;}
                if(found)++unions[gap];
            }
        }
        if(delta||shift)throw std::runtime_error("truncated chunk");
    }
    std::cout<<total<<" rows "<<sparse<<" sparse fronts\n";
    for(int gap=0;gap<13;++gap)std::cout<<gap<<" "<<counts[gap]<<" "<<unions[gap]<<"\n";
}
