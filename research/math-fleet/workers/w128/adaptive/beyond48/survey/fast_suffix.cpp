// For each fixed left pattern, rule out a right extension of the given size.
// Completes an AP only when its first three ordered terms have been chosen.
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
using U=std::uint64_t;
using W=__uint128_t;
constexpr U all=(U{1}<<45)-1;
struct Edge { W earlier; U last; };
std::array<std::vector<Edge>,45> edges;
std::array<unsigned char,1<<15> rank15{};
std::vector<std::vector<U>> partitions;
std::uint64_t nodes,max_nodes,successes,patterns;
U extract(U m,U p) {
#if defined(__BMI2__)
    return _pext_u64(m,p);
#else
    U v=0,x=1;while(p){U b=p&-p;if(m&b)v|=x;p^=b;x<<=1;}return v;
#endif
}
void init() {
    for(int m=1;m<(1<<15);++m) {
        int ap=0;
        for(int d=1;d<=4&&!ap;++d){int a=m&(m>>d)&(m>>(2*d))&(m>>(3*d));if(a){int b=a&-a;ap=b|(b<<d)|(b<<(2*d))|(b<<(3*d));}}
        if(!ap)rank15[m]=std::popcount(static_cast<unsigned>(m));
        else while(ap){int b=ap&-ap;ap^=b;rank15[m]=std::max(rank15[m],rank15[m^b]);}
    }
    for(int i=0;i<45;++i){
        int c=45+i;
        for(int d=1;2*d<=c&&c+d<90;++d)edges[i].push_back({(W{1}<<(c-2*d))|(W{1}<<(c-d)),U{1}<<(i+d)});
    }
    for(int step: {1,3,2,4}) for(int offset: {0,5,10}){
        std::vector<U> pieces;
        for(int a=0;a<step;++a){U part=0;int index=offset;
            for(int i=a;i<45;i+=step){part|=U{1}<<i;if(++index==15){pieces.push_back(part);part=0;index=0;}}
            if(part)pieces.push_back(part);
        }
        partitions.push_back(pieces);
    }
}
bool explore(W prior,U available,int need) {
    ++nodes;
    if(need==0)return true;
    if(std::popcount(available)<need)return false;
    for(const auto &pieces:partitions) {
        int total=0;for(U p:pieces)total+=rank15[extract(available,p)];
        if(total<need)return false;
    }
    while(std::popcount(available)>=need){
        int i=std::countr_zero(available);U b=U{1}<<i;available^=b;U child=available;
        for(const auto &e:edges[i])if((prior&e.earlier)==e.earlier)child&=~e.last;
        if(explore(prior|(W{b}<<45),child,need-1))return true;
    }
    return false;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;init();std::ifstream in(argv[1]);U m;
    const int need=std::stoi(argv[2]);
    while(in>>m) {
        W x=m;U available=all;
        for(int d=1;d<23;++d) {
            W start=x&(x>>d)&(x>>(2*d));available &= ~static_cast<U>((start<<(3*d))>>45);
        }
        auto before=nodes;if(explore(x,available,need)){++successes;std::cerr<<"extension for "<<m<<'\n';}
        max_nodes=std::max(max_nodes,nodes-before);++patterns;
    }
    std::cout<<"{\"patterns\":"<<patterns<<",\"right_need\":"<<need<<",\"nodes\":"<<nodes<<",\"max_nodes\":"<<max_nodes<<",\"extensions\":"<<successes<<"}\n";
}
