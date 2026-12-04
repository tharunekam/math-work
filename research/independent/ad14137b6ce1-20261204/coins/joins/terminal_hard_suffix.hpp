#include <array>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <stdexcept>
#include <vector>

class HardSuffixTable {
    using Mask = std::array<std::uint64_t,8>;
    struct Row {
        unsigned chunks=0;
        Mask all{};
        std::array<std::vector<Mask>,2> lookup;
    };
    unsigned budget;
    bool joint;
    std::vector<Row> rows;

    static unsigned integer(std::istream& in) {
        std::uint32_t v=0;
        in.read(reinterpret_cast<char*>(&v),sizeof(v));
        return v;
    }

    bool extend(const Row& row, int side, std::uint64_t frontier, Mask& hit) const {
        auto positive=static_cast<std::uint32_t>(frontier>>32);
        auto negative=static_cast<std::uint32_t>(frontier);
        while(positive) {
            unsigned p=__builtin_ctz(positive), n=31-__builtin_clz(negative);
            positive&=positive-1;
            negative^=std::uint32_t(1)<<n;
            const auto& cover=row.lookup[side][(budget-p)*(budget+1)+budget-n];
            for(unsigned j=0;j<row.chunks;++j)hit[j]|=cover[j];
        }
        for(unsigned j=0;j<row.chunks;++j)
            if(hit[j]!=row.all[j])return false;
        return true;
    }
public:
    HardSuffixTable(int m,int width):budget(m) {
        const char* path=std::getenv("COIN_HARD_SUFFIX_TABLE");
        if(!path)throw std::runtime_error("missing COIN_HARD_SUFFIX_TABLE");
        std::ifstream in(path,std::ios::binary);
        unsigned mb=integer(in),w=integer(in);
        joint=integer(in)!=0;
        if(mb!=budget||w<static_cast<unsigned>(width))throw std::runtime_error("wrong suffix table");
        rows.resize(width+1);
        for(auto& row:rows){
            unsigned count=integer(in);
            if(count<1||count>512)throw std::runtime_error("unsupported suffix table size");
            row.chunks=(count+63)/64;
            for(unsigned j=0;j<row.chunks;++j)row.all[j]=~std::uint64_t(0);
            if(count%64)row.all[row.chunks-1]=(std::uint64_t(1)<<(count%64))-1;
            for(auto& table:row.lookup){
                table.resize((budget+1)*(budget+1));
                for(auto& mask:table)
                    in.read(reinterpret_cast<char*>(mask.data()),row.chunks*sizeof(std::uint64_t));
            }
        }
        if(!in)throw std::runtime_error("invalid suffix table");
    }
    bool covers(std::uint64_t a,std::uint64_t b,unsigned t) const {
        const auto& row=rows[t];
        Mask hit{};
        if(extend(row,0,a,hit))return true;
        if(!joint){
            hit={};
            // The single table covers 2^t-y for y>0.  At y=0 a high
            // witness for n or a spare negative term on n+1 suffices.
            if(!a && !(static_cast<std::uint32_t>(b)&((std::uint32_t(1)<<budget)-1)))return false;
        }
        return extend(row,1,b,hit);
    }
};
