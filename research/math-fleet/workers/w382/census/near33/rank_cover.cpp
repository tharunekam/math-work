#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using Word=std::uint64_t;
constexpr unsigned width=33, goal=18;
constexpr Word full=(Word(1)<<width)-1;
std::array<unsigned char,1u<<20> ranks;
std::unordered_map<Word,unsigned> scores;
std::vector<Word> winners;
std::vector<unsigned char> code;
std::uint64_t rejects=0;
Word forbidden(Word w){
    Word ban=0;
    for(unsigned d=1;3*d<width;++d){
        Word a=w>>d,b=w>>(2*d),c=w>>(3*d),x=w<<d,y=w<<(2*d),z=w<<(3*d);
        ban|=(a&b&c)|(x&a&b)|(y&x&a)|(z&y&x);
    }
    return ban&full;
}
unsigned rank_upper(Word av){
    if(std::popcount(av)<goal)return std::popcount(av);
    auto it=scores.find(av);if(it!=scores.end())return it->second;
    std::array<unsigned,width+1> cost;cost.fill(width+1);cost[0]=0;
    for(unsigned i=0;i<width;++i){
        Word tail=av>>i;
        for(unsigned n=1;n<=20&&i+n<=width;++n)
            cost[i+n]=std::min(cost[i+n],cost[i]+ranks[tail&((Word(1)<<n)-1)]);
    }
    if(scores.size()<2000000)scores.emplace(av,cost.back());
    return cost.back();
}
void visit(Word w,Word available,int method){
    if(std::popcount(w)==goal){winners.push_back(w);code.push_back('A');return;}
    if(rank_upper(available)<goal){++rejects;code.push_back('0');return;}
    Word open=available&~w;if(!open)throw std::runtime_error("invalid rank ceiling");
    unsigned chosen=std::countr_zero(open);int best=std::numeric_limits<int>::min();
    if(method){
        for(Word s=open;s;s&=s-1){
            auto j=std::countr_zero(s);Word b=Word(1)<<j;
            const Word yes=available&~forbidden(w|b),no=available^b;
            auto cy=rank_upper(yes),cn=rank_upper(no);
            int metric=0;
            if(method==1)metric=-1000*int(std::max(cn,cy))-100*int(cn+cy)-int(std::popcount(yes));
            if(method==2)metric=10000*((cn<goal)+(cy<goal))-300*int(cn+cy)-int(std::popcount(yes));
            if(metric>best){best=metric;chosen=j;}
        }
    }
    Word b=Word(1)<<chosen;code.push_back('P'+chosen);
    visit(w,available^b,method);visit(w|b,available&~forbidden(w|b),method);
}
int main(int argc,char**argv){
    if(argc!=5)throw std::runtime_error("rank table, reference census, method and output tree");
    std::ifstream bin(argv[1],std::ios::binary);if(!bin.read((char*)ranks.data(),ranks.size())||bin.peek()!=std::char_traits<char>::eof())throw std::runtime_error("rank size");
    visit(0,full,std::stoi(argv[3]));
    std::sort(winners.begin(),winners.end());
    std::ifstream f(argv[2]);for(auto w:winners){Word b;if(!(f>>b)||b!=w)throw std::runtime_error("census mismatch");}
    Word extra;if(f>>extra)throw std::runtime_error("incomplete");
    std::ofstream out(argv[4],std::ios::binary);out.write((char*)code.data(),code.size());if(!out)throw std::runtime_error("write");
    std::cout<<"method "<<argv[3]<<" states "<<code.size()<<" rejected "<<rejects<<" accepted "<<winners.size()<<" rank evaluations "<<scores.size()<<'\n';
}
