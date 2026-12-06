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
    std::set<Word> retained,front;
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
            if(std::popcount(word&4095)<=2)front.insert(word);
            for(int a=0;a<=12;++a)if(std::popcount((word>>a)&mask)>=19){
                ++occurrences;retained.insert(word);
            }
        }
        if(delta||shift)throw std::runtime_error("truncated chunk");
    }
    std::cout<<total<<' '<<occurrences<<' '<<retained.size()<<' '<<front.size()<<'\n';
    for(auto word:retained)std::cout<<word<<' ';
    std::cout<<'\n';
    for(auto word:front)std::cout<<word<<' ';
    std::cout<<'\n';
}
