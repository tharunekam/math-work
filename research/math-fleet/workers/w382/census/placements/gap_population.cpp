#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using Word=std::uint64_t;
int main(int argc,char** argv){
    if(argc!=17 && argc!=19) throw std::runtime_error("expected eight file and initial word pairs");
    std::ofstream physical;
    if(argc==19){
        if(std::string(argv[17])!="--emit") throw std::runtime_error("unknown option");
        physical.open(argv[18]);
        if(!physical) throw std::runtime_error("cannot create output");
    }
    constexpr Word mask=(Word(1)<<33)-1;
    std::size_t counts[13]={},unions[13]={};
    std::size_t sparse=0;
    std::size_t total=0,occurrences=0;
    for(int field=1;field<17;field+=2){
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
            bool found=false;unsigned positions=0;
            for(int gap=0;gap<13;++gap){
                int a=12-gap;
                if(std::popcount((word>>a)&mask)>=18){++counts[gap];found=true;positions|=1u<<a;}
                if(found)++unions[gap];
            }
            if(found && physical.is_open())physical<<word<<' '<<positions<<'\n';
        }
        if(delta||shift)throw std::runtime_error("truncated chunk");
    }
    if(physical.is_open()){physical.close();if(!physical) throw std::runtime_error("could not write all profiles");}
    std::cout<<total<<" rows "<<sparse<<" sparse fronts\n";
    for(int gap=0;gap<13;++gap)std::cout<<gap<<" "<<counts[gap]<<" "<<unions[gap]<<"\n";
}
