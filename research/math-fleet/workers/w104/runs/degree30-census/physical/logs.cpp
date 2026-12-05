// Complete-period discrete logarithms for the six physical inputs, using a sparse table.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::uint32_t;
struct Row { Word exponent, target; std::array<Word,3> inputs; };

int main(int argc,char** argv) {
    if(argc!=3) throw std::runtime_error("expected input.csv output.csv");
    constexpr Word q=Word(1)<<30, order=q-1, polynomial=0x40000053;
    constexpr Word filter_size=Word(1)<<20;
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    std::string line;
    if(!in||!out||!std::getline(in,line)||line!="exponent,target,x0,x1,x2")
        throw std::runtime_error("invalid certificate header");
    std::vector<Row> rows;
    std::vector<unsigned char> filter(filter_size);
    std::unordered_map<Word,Word> log;
    while(std::getline(in,line)) {
        for(auto &c:line) if(c==',') c=' ';
        std::istringstream stream(line); Row row{};
        auto& x=row.inputs;
        if(!(stream>>row.exponent>>row.target>>x[0]>>x[1]>>x[2])||!row.exponent||
           row.exponent>=order||row.target>=q||!(x[0]<x[1]&&x[1]<x[2]&&x[2]<q)||
           ((x[0]|x[1]|x[2])&1)) throw std::runtime_error("invalid witness");
        for(auto word:x) for(Word tag: {word,word^1U}) {
            log.emplace(tag,order);
            filter[tag&(filter_size-1)]=1;
        }
        rows.push_back(row);
    }
    Word value=1;
    for(Word j=0;j<order;j++) {
        if(filter[value&(filter_size-1)]) {
            auto it=log.find(value);
            if(it!=log.end()) it->second=j;
        }
        value<<=1;
        if(value&q) value^=polynomial;
        if(value==1 && j+1!=order) throw std::runtime_error("short multiplier period");
    }
    if(value!=1) throw std::runtime_error("generator does not close");
    for(const auto& [word,power]:log) if(word!=0 && power==order)
        throw std::runtime_error("required field word has no logarithm");
    out<<"exponent,target,x0,l0,r0,x1,l1,r1,x2,l2,r2\n";
    for(const auto& r:rows) {
        out<<r.exponent<<','<<r.target;
        for(auto x:r.inputs) out<<','<<x<<','<<log.at(x)<<','<<log.at(x^1U);
        out<<'\n';
    }
    if(!out) throw std::runtime_error("output write failed");
}
