// Add discrete logarithms of the six certified input words for Lean's checked table lookups.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Word=std::uint32_t;
int main(int argc,char** argv) {
    if(argc!=3) throw std::runtime_error("input.csv output.csv expected");
    constexpr Word q=Word(1)<<26, M=q-1,mod=0x4000047;
    std::vector<Word> log(q,M);
    Word v=1;
    for(Word j=0;j<M;++j) {
        if(log[v]!=M)throw std::runtime_error("short multiplier cycle");
        log[v]=j;
        v<<=1;
        if(v&q) v^=mod;
    }
    if(v!=1) throw std::runtime_error("cycle failed to close");
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    std::string line;
    if(!in||!out||!std::getline(in,line)||line!="exponent,target,x0,x1,x2,pairs_examined")
        throw std::runtime_error("invalid certificate header");
    out<<"exponent,target,x0,l0,r0,x1,l1,r1,x2,l2,r2\n";
    while(std::getline(in,line)){
        for(auto &c:line)if(c==',')c=' ';
        std::istringstream s(line);
        std::array<Word,3> x{};
        Word d,b,count;
        if(!(s>>d>>b>>x[0]>>x[1]>>x[2]>>count)||b>=q||!d||d>=M||count!=x[2]/2+1||
          x[0]>=x[1]||x[1]>=x[2]||x[2]>=q||(x[0]|x[1]|x[2])%2)
            throw std::runtime_error("invalid field witness row");
        out<<d<<','<<b;
        for(Word a:x)out<<','<<a<<','<<log[a]<<','<<log[a^1];
        out<<'\n';
    }
}
