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
    int moves[32][32];static Full lookup[32][4][256]{};
    for(int g=0;g<32;g++){
        for(int k=0;k<32;k++)if(!(std::cin>>moves[g][k])||moves[g][k]<0||moves[g][k]>=32)return 2;
        for(int j=0;j<4;j++)for(int c=1;c<256;c++)lookup[g][j][c]=lookup[g][j][c&(c-1)] | (Full(1)<<moves[g][8*j+__builtin_ctz(c)]);
    }
    auto move=[&](Full x,int g){return lookup[g][0][x&255]|lookup[g][1][(x>>8)&255]|lookup[g][2][(x>>16)&255]|lookup[g][3][x>>24];};
    std::set<Full> roots;for(int j=0;j<72;j++){Full v;if(!(std::cin>>v)||__builtin_popcount(v)!=4)return 2;roots.insert(v);}
    std::array<Full,65536> scatter{};for(unsigned h=1;h<65536;h++)scatter[h]=scatter[h&(h-1)]|(Full(1)<<(2*__builtin_ctz(h)));
    std::set<Full> representatives;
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
        std::set<Full> orbit;for(int g=0;g<32;g++)if(!(moves[g][0]&1)){
            Full image=move(scatter[e],g);if(image&0xaaaaaaaau)return 3;orbit.insert(image);
        }
        if(*orbit.begin()!=scatter[e])continue;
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
                    total[n]+=orbit.size();Full marks=scatter[e]|(scatter[h]<<1),best=marks;
                    for(int g=1;g<32;g++)best=std::min(best,move(marks,g));
                    representatives.insert(best);
                }
            }
        }
    }
    for(int k=8;k<=18;k++)std::cerr<<total[k]<<(k==18?'\n':' ');
    for(Full v:representatives)std::cout<<v<<'\n';
}
