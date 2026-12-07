#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using Half=std::uint16_t;
using Word=std::uint64_t;
using Full=std::uint32_t;
static constexpr int words=1024;
using Table=std::array<Word,words>;
struct Block{Half even=0,odd=0;std::array<Table,4> banned{};};
int main(){
    std::set<Full> roots;
    for(int b=0;b<3;b++){
        std::array<int,4> labels{};for(int &x:labels)if(!(std::cin>>x)||x<0||x>=32)return 2;
        for(int t=0;t<32;t++){Full bit=0;for(int x:labels)bit|=Full(1)<<((x+t)%32);roots.insert(bit);}
    }
    if(roots.size()!=72)return 2;
    std::vector<Block> rows(72);int index=0;
    for(Full r:roots){
        auto &b=rows[index++];
        for(int x=0;x<16;x++){
            if((r>>(2*x))&1)b.even|=Half(1)<<x;
            if((r>>(2*x+1))&1)b.odd|=Half(1)<<x;
        }
        for(unsigned h=0;h<65536;h++){
            int c=__builtin_popcount(h&b.odd);
            if(c<=3)b.banned[3-c][h>>6]|=Word(1)<<(h&63);
        }
    }
    std::array<int,33> total{};
    for(unsigned e=0;e<65536;e++){
        std::set<Half> orbit;for(int i=0;i<16;i++)orbit.insert(Half((e<<i)|(e>>(16-i))));
        if(*orbit.begin()!=e)continue;
        Table admissible;admissible.fill(~Word(0));
        for(const auto &r:rows){
            int c=__builtin_popcount(e&r.even);if(c>3)continue;
            const auto &bad=r.banned[c];
            for(int j=0;j<words;j++)admissible[j]&=~bad[j];
        }
        int n0=__builtin_popcount(e);
        for(int j=0;j<words;j++){
            for(Word w=admissible[j];w;w&=w-1){
                unsigned h=64*j+__builtin_ctzll(w);int n=n0+__builtin_popcount(h);
                if(n<8||n>18)continue;
                int full=0;
                for(const auto &r:rows)full+=((e&r.even)==r.even)&&((h&r.odd)==r.odd);
                if(n==8+full)total[n]+=orbit.size();
            }
        }
    }
    for(int k=8;k<=18;k++)std::cout<<total[k]<<(k==18?'\n':' ');
}
