// Enumerate all invariant four-dimensional top families in the nine-vertex gap.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using Bits=unsigned __int128;
int high(Bits x){auto hi=std::uint64_t(x>>64);return hi?127-std::countl_zero(hi):63-std::countl_zero(std::uint64_t(x));}
struct Basis {
    std::array<Bits,126> pivots{};
    int rank=0;
    bool add(Bits x) {
        while(x) { int i=high(x); if(!pivots[i]){pivots[i]=x;++rank;return true;} x^=pivots[i];}
        return false;
    }
};
struct Scan {
    int cycle;
    std::array<int,512> tri_id{},tet_id{};
    std::array<Bits,512> top_bd{},tet_bd{};
    std::vector<int> tets;
    std::vector<std::vector<int>> orbits;
    std::vector<int> chosen;
    std::array<std::array<std::uint64_t,3>,40> tally{};
    int move(int x)const{
        std::vector<int> lengths;
        if(cycle==4311)lengths={4,3};
        else if(cycle==432)lengths={4,3,2};
        else if(cycle==6111)lengths={6};
        else if(cycle==621)lengths={6,2};
        else if(cycle==63)lengths={6,3};
        else lengths={cycle};
        int y=x,offset=0;
        for(int length:lengths){int mask=(1<<length)-1,low=(x>>offset)&mask;
            int rotated=((low<<1)&mask)|(low>>(length-1));
            y=(y&~(mask<<offset))|(rotated<<offset);offset+=length;}
        return y;
    }
    void build(){
        int tri=0,tet=0;
        for(unsigned x=0;x<512;++x)if(std::popcount(x)==3)tri_id[x]=tri++;else if(std::popcount(x)==4){tet_id[x]=tet++;tets.push_back(x);}
        std::array<bool,512> seen{};
        for(unsigned x=0;x<512;++x){
            int k=std::popcount(x);if(k!=4&&k!=5)continue;
            for(unsigned b=x;b;b&=b-1){
                int r=x^(b&-b);
                if(k==4)tet_bd[x]|=Bits(1)<<tri_id[r];
                else top_bd[x]|=Bits(1)<<tet_id[r];
            }
            if(k==5&&!seen[x]){
                std::vector<int> orbit;
                int y=x; do{seen[y]=true;orbit.push_back(y);y=move(y);}while(y!=int(x));
                orbits.push_back(orbit);
            }
        }
    }
    void classify(){
        int f=chosen.size(); Basis top,lower;Bits occupied=0;
        for(int t:chosen)if(!top.add(top_bd[t])){++tally[f][0];return;}else occupied|=top_bd[t];
        int count=0;
        for(Bits rest=occupied;rest;){int i=high(rest);rest^=Bits(1)<<i;++count;lower.add(tet_bd[tets[i]]);}
        if(count-f!=lower.rank){++tally[f][1];return;}
        ++tally[f][2];std::cout<<cycle<<" "<<f;for(int t:chosen)std::cout<<" "<<t;std::cout<<"\n";
    }
    void enumerate(int start){
        if(chosen.size()>=31)classify();
        for(int i=start;i<int(orbits.size());++i)if(chosen.size()+orbits[i].size()<=39){
            auto size=chosen.size();chosen.insert(chosen.end(),orbits[i].begin(),orbits[i].end());
            enumerate(i+1);chosen.resize(size);
        }
    }
    void run(){
        build();enumerate(0);
        for(int f=31;f<=39;++f)if(tally[f][0]+tally[f][1]+tally[f][2])
            std::cerr<<cycle<<" "<<f<<" "<<tally[f][0]<<" "<<tally[f][1]<<" "<<tally[f][2]<<"\n";
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int cycle=std::atoi(argv[1]);if(cycle!=5 && cycle!=7 && cycle!=8 && cycle!=4311 && cycle!=432 && cycle!=6111 && cycle!=621 && cycle!=63)return 2;
    Scan scan{cycle};scan.run();
}
