#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Word=std::uint64_t;
struct Row { Word low=0,high=0; };
constexpr Word all=(Word(1)<<45)-1;
using Table=std::array<unsigned char,1u<<20>;
unsigned upper(Word allowed,const Table& ranks) {
    std::array<unsigned,46> suffix;
    suffix.fill(46);suffix.back()=0;
    for(int start=44;start>=0;--start)
        for(unsigned k=1;k<=20&&start+k<=45;++k)
            suffix[start]=std::min(suffix[start],suffix[start+k]+ranks[(allowed>>start)&((1u<<k)-1)]);
    return suffix[0];
}
struct Verification {
    const Table& ranks; const std::vector<Row>& rules; const std::string& data;
    Word left; unsigned bound; std::size_t cur=0, leaves=0;
    void run(Word right,Word omitted) {
        if(cur==data.size())throw std::runtime_error("partial tree");
        auto c=static_cast<unsigned char>(data[cur++]);
        if(c=='0'){
            Word available=all^omitted;
            for(auto r:rules){
                if(r.low&~left)continue;
                Word missing=r.high&~right;
                if(std::has_single_bit(missing))available&=~missing;
            }
            if(upper(available,ranks)>bound)throw std::runtime_error("invalid terminal bound");
            ++leaves;return;
        }
        if(c<='0'||c>'0'+45)throw std::runtime_error("unexpected opcode");
        Word bit=Word(1)<<(c-'0'-1);
        if(bit&(right|omitted))throw std::runtime_error("repeated split");
        run(right,omitted|bit);run(right|bit,omitted);
    }
};
int main(int argc,char**argv) {
    if(argc<3)throw std::runtime_error("20-bit rank table followed by certificate files");
    Table cap;std::ifstream f(argv[1],std::ios::binary);
    if(!f.read(reinterpret_cast<char*>(cap.data()),cap.size())||f.peek()!=std::char_traits<char>::eof())throw std::runtime_error("rank size");
    std::vector<Row> rules;
    for(unsigned step=1;3*step<90;++step)for(unsigned a=0;a+3*step<90;++a){
        Row r;for(unsigned j=a,t=0;t<4;++t,j+=step){
            if(j<45)r.low|=Word(1)<<j;else r.high|=Word(1)<<(j-45);
        }
        rules.push_back(r);
    }
    for(int i=2;i<argc;++i){
        std::ifstream input(argv[i]);if(!input)throw std::runtime_error("missing certificate");
        Word w;unsigned k;std::string program;
        std::size_t runs=0,leaves=0,nodes=0;
        while(input>>w>>k>>program){
            if(w>all||k>45)throw std::runtime_error("input");
            Verification check{cap,rules,program,w,k};check.run(0,0);
            if(check.cur!=program.size())throw std::runtime_error("trailing program");
            ++runs;leaves+=check.leaves;nodes+=check.cur;
        }
        if(!input.eof())throw std::runtime_error("malformed certificate");
        std::cout<<argv[i]<<" cases "<<runs<<" nodes "<<nodes<<" leaves "<<leaves<<'\n';
    }
}
