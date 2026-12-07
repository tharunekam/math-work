#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Word = std::uint64_t;
constexpr unsigned width = 22, full = (1u << width)-1;

unsigned front(Word w) {
    unsigned field=0;
    for (unsigned i=0; i<width; ++i) field |= ((w>>(44-i))&1) << i;
    return field;
}
unsigned banned(Word w) {
    // Three sites in the first half force the fourth into the nearest 22 facing sites.
    Word result=0;
    for (unsigned d=1; d<=22; ++d) {
        Word last = w & (w<<d) & (w<<(2*d));
        result |= last >> (45-d);
    }
    if (result > full) throw std::runtime_error("crossing site outside 22");
    return result;
}
template<typename F>
void scan(int argc, char** argv, F visit) {
    if(argc!=17) throw std::runtime_error("expected eight paths and previous masks");
    unsigned total=0;
    for(int i=1;i<argc;i+=2) {
        std::ifstream inp(argv[i],std::ios::binary);
        if(!inp) throw std::runtime_error("missing population file");
        Word word=std::stoull(argv[i+1]), delta=0;
        unsigned shift=0;
        char byte;
        while(inp.get(byte)) {
            unsigned c=static_cast<unsigned char>(byte);
            if(shift>=49) throw std::runtime_error("oversized difference");
            delta|= Word(c&127)<<shift;
            if(c&128){shift+=7;continue;}
            if(!delta) throw std::runtime_error("non-increasing input");
            word+=delta; shift=0; delta=0; ++total;
            if(word>>45 || std::popcount(word)!=21) throw std::runtime_error("invalid profile");
            visit(word);
        }
        if(!inp.eof() || shift || delta) throw std::runtime_error("truncated population file");
    }
    if(total!=8281508)throw std::runtime_error("wrong population");
}
void down(std::vector<unsigned>& count) {
    for(unsigned size=1;size<=full;size*=2)
        for(unsigned base=0;base<=full;base+=2*size)
            for(unsigned t=0;t<size;++t) count[base+size+t]+=count[base+t];
}
int main(int argc,char**argv) {
    std::vector<unsigned> count(full+1), survivors(full+1);
    scan(argc,argv,[&](Word w){++count[front(w)];});
    unsigned prefixes=std::count_if(count.begin(),count.end(),[](unsigned x){return x!=0;});
    down(count);
    Word forward=0,positive=0;
    std::array<unsigned,25> bins{};
    scan(argc,argv,[&](Word w){
        unsigned available=full ^ banned(w), partners=count[available];
        forward+=partners;
        ++bins[std::bit_width(partners)];
        if(partners){++positive;++survivors[front(w)];}
    });
    down(survivors);
    Word restricted=0, positive2=0;
    scan(argc,argv,[&](Word w){
        unsigned m=full ^ banned(w);
        if(!count[m])return;
        restricted+=survivors[m];
        if(survivors[m])++positive2;
    });
    std::cout<<"physical_masks 8281508\nfronts "<<prefixes<<"\nforward_pairs "<<forward
             <<"\nforward_nonempty_profiles "<<positive<<"\nrestricted_forward_pairs "<<restricted
             <<"\nremaining_one_sided_profiles "<<positive2<<"\ncounts_by_bit_width";
    for(auto x:bins)std::cout<<' '<<x;
    std::cout<<'\n';
}
