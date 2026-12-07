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
    for(int b=0;b<9;b++){
        std::array<int,4> labels{};for(int &x:labels)if(!(std::cin>>x)||x<0||x>=32)return 2;
        for(int t=0;t<32;t++){Full bit=0;for(int x:labels)bit|=Full(1)<<(x^t);roots.insert(bit);}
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
    std::array<int,33> total{};std::set<Full> representatives;
    for(unsigned e=0;e<65536;e++){
        std::set<Half> orbit;for(int g=0;g<16;g++){Half image=0;for(int i=0;i<16;i++)if((e>>i)&1)image|=Half(1)<<(i^g);orbit.insert(image);}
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
                if(n==8+full){
                    total[n]+=orbit.size();Full best=~Full(0);
                    for(int g=0;g<32;g++){Full image=0;for(int i=0;i<16;i++){
                        if((e>>i)&1)image|=Full(1)<<((2*i)^g);
                        if((h>>i)&1)image|=Full(1)<<((2*i+1)^g);
                    }best=std::min(best,image);}
                    representatives.insert(best);
                }
            }
        }
    }
    for(int k=8;k<=18;k++)std::cerr<<total[k]<<(k==18?'\n':' ');
    for(Full v:representatives)std::cout<<v<<'\n';
}
