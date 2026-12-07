#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;
constexpr std::array<int, 10> moduli = {72,5,7,11,13,17,19,23,29,31};

struct Row {
    U h, t, d;
    std::vector<std::pair<U,U>> ranges;
};
struct ModularTable {
    int modulus;
    std::vector<unsigned char> entries;
    explicit ModularTable(int m) : modulus(m), entries(m*m*m,0) {
        std::vector<unsigned char> square(m,0);
        for (int d=0; d<m; ++d) {
            std::fill(square.begin(),square.end(),0);
            for (int y=0; y<m; ++y) square[d*y*y%m]=1;
            for (int t=0; t<m; ++t) for (int c=0; c<m; ++c) {
                entries[(d*m+t)*m+c]=square[(1+t*c)%m];
            }
        }
    }
    const unsigned char* row(U d,U t) const {
        return entries.data()+((d%modulus)*modulus+t%modulus)*modulus;
    }
};
bool square(W value) {
    U root=static_cast<U>(sqrtl(static_cast<long double>(value)));
    while (W(root)*root>value) --root;
    while (W(root+1)*(root+1)<=value) ++root;
    return W(root)*root==value;
}
bool exact(U c,const Row& row) {
    W value=1+W(c)*row.t;
    return value%row.d==0 && square(value/row.d);
}
int main(int argc,char**argv) {
    if(argc!=2) return 2;
    std::ifstream input(argv[1]);
    if(!input) return 3;
    std::vector<ModularTable> tables;
    for(int modulus:moduli) tables.emplace_back(modulus);
    U A,B,g,regions=0,visits=0,modular_survivors=0,primitive_survivors=0,hits=0,wheel_visits=0;
    int size,need;
    while(input>>A>>B>>g>>size>>need) {
        std::vector<Row> rows(size);
        for(auto& row:rows) {
            int count;
            input>>row.h>>row.t>>row.d>>count;
            for(int j=0;j<count;++j) {
                U lo,hi;
                input>>lo>>hi;
                row.ranges.emplace_back(lo,hi);
            }
        }
        if(!input) return 4;
        ++regions;
        const std::size_t wordCount=(rows.size()+63)/64;
        std::vector<std::vector<U>> masks;
        for(const auto& table:tables) {
            masks.emplace_back(table.modulus*wordCount,0);
            for(std::size_t index=0;index<rows.size();++index) {
                const auto* possible=table.row(rows[index].d,rows[index].t);
                for(int c=0;c<table.modulus;++c) {
                    if(possible[c]) masks.back()[c*wordCount+index/64]|=U(1)<<(index%64);
                }
            }
        }
        std::vector<U> live(wordCount);
        std::set<U> found;
        constexpr U wheel=2520;
        std::vector<U> residueMask(wordCount);
        for(int anchor=0;anchor<=size-need;++anchor) {
            const Row& row=rows[anchor];
            const std::size_t firstWord=anchor/64;
            for(auto [lo,hi]:row.ranges) {
                W numerator=W(row.d)*lo*lo-1;
                if(numerator%row.t) return 5;
                W firstCoefficient=numerator/row.t;
                U lastIndex=(hi-lo)/row.t;
                visits+=lastIndex+1;
                U residue=static_cast<U>(firstCoefficient%wheel);
                U increment=static_cast<U>((2*W(row.d)*lo+W(row.d)*row.t)%wheel);
                U secondDifference=static_cast<U>((2*W(row.d)*row.t)%wheel);
                U residueCount=std::min(wheel,lastIndex+1);
                for(U offset=0;offset<residueCount;++offset) {
                    int possible=0;
                    for(std::size_t word=firstWord;word<wordCount;++word) {
                        U mask=~U(0);
                        for(std::size_t j=0;j<3;++j) {
                            mask&=masks[j][(residue%tables[j].modulus)*wordCount+word];
                        }
                        if(word==firstWord) mask&=~U(0)<<(anchor%64);
                        residueMask[word]=mask;
                        possible+=__builtin_popcountll(mask);
                    }
                    residue=(residue+increment)%wheel;
                    increment=(increment+secondDifference)%wheel;
                    if(possible<need) continue;
                    U y=lo+row.t*offset;
                    W coefficient=(W(row.d)*y*y-1)/row.t;
                    for(U index=offset;;index+=wheel) {
                        ++wheel_visits;
                        if(coefficient>UINT64_MAX) return 6;
                        U c=static_cast<U>(coefficient);
                        bool passes=c>0 && c!=A*g && c!=B*g;
                        for(std::size_t word=firstWord;word<wordCount;++word) {
                            live[word]=residueMask[word];
                        }
                        for(std::size_t j=3;passes && j<tables.size();++j) {
                            const U* allowed=masks[j].data()+(c%tables[j].modulus)*wordCount;
                            int surviving=0;
                            for(std::size_t word=firstWord;word<wordCount;++word) {
                                live[word]&=allowed[word];
                                surviving+=__builtin_popcountll(live[word]);
                            }
                            passes=surviving>=need;
                        }
                        if(passes) {
                            ++modular_survivors;
                            if(std::gcd(c,g)==1) {
                                ++primitive_survivors;
                                int successes=0;
                                for(std::size_t word=firstWord;word<wordCount && successes<need;++word) {
                                    U candidates=live[word];
                                    while(candidates && successes<need) {
                                        const unsigned bit=__builtin_ctzll(candidates);
                                        candidates&=candidates-1;
                                        if(exact(c,rows[word*64+bit])) ++successes;
                                    }
                                }
                                if(successes>=need && found.insert(c).second) {
                                    std::cout<<A*g<<" "<<B*g<<" "<<c;
                                    for(const auto& point:rows) if(exact(c,point)) {
                                        std::cout<<" "<<point.h/g;
                                    }
                                    std::cout<<"\n"<<std::flush;
                                    ++hits;
                                }
                            }
                        }
                        if(lastIndex-index<wheel) break;
                        coefficient+=2*W(row.d)*y*wheel+W(row.d)*row.t*wheel*wheel;
                        y+=row.t*wheel;
                    }
                }
            }
        }
        if(regions%1000==0) {
            std::cerr<<"regions="<<regions<<" candidates="<<visits
                     <<" wheel="<<wheel_visits<<" modular="<<modular_survivors<<" primitive="<<primitive_survivors
                     <<" affirmative="<<hits<<"\n";
        }
    }
    std::cerr<<"DONE regions="<<regions<<" candidates="<<visits
             <<" wheel="<<wheel_visits<<" modular="<<modular_survivors<<" primitive="<<primitive_survivors
             <<" affirmative="<<hits<<"\n";
}

