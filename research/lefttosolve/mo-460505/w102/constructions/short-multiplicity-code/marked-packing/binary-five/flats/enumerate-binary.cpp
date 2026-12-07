#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <set>
#include <vector>
using Bits=std::uint32_t;
static std::vector<Bits> blocks;
static std::array<int,33> totals{},orbits{};
static std::uint64_t branches=0;
static int size(Bits x){return __builtin_popcount(x);}
static Bits translate(Bits x,int d){
    constexpr Bits masks[]={0x55555555u,0x33333333u,0x0f0f0f0fu,0x00ff00ffu,0x0000ffffu};
    for(int i=0;i<5;i++)if(d&(1<<i)){
        Bits low=masks[i];int step=1<<i;
        x=((x&low)<<step)|((x&~low)>>step);
    }
    return x;
}
static bool propagate(Bits &yes,Bits &no){
    bool changed=true;
    while(changed){
        changed=false;
        for(Bits b:blocks){
            int inside=size(b&yes);
            if(inside==3){
                if(b&no)return false;
                yes|=b;changed=true;
            }else if(inside==2 && size(b&no)==1){
                Bits x=b&~(yes|no);no|=x;changed=true;
            }
        }
    }
    return true;
}
static void enumerate(Bits yes,Bits no){
    branches++;
    if(!propagate(yes,no)||size(yes)>18||size(no)>24)return;
    Bits free=~(yes|no);
    if(free){
        Bits x=free&-free;
        enumerate(yes|x,no);enumerate(yes,no|x);
        return;
    }
    int n=size(yes),p=0;
    for(Bits b:blocks) p+=(yes&b)==b;
    if(p!=n-8)return;
    totals[n]++;
    for(int k=1;k<32;k++)if(translate(yes,k)<yes)return;
    orbits[n]++;
    std::cout<<yes<<"\n";
}
int main(){
    for(int b=0;b<9;b++){
        Bits m=0;for(int i=0;i<4;i++){int y;if(!(std::cin>>y)||y<0||y>=32)return 2;m|=Bits(1)<<y;}
        if(size(m)!=4)return 2;
        for(int k=0;k<32;k++)blocks.push_back(translate(m,k));
    }
    std::sort(blocks.begin(),blocks.end());blocks.erase(std::unique(blocks.begin(),blocks.end()),blocks.end());
    if(blocks.size()!=72)return 2;
    enumerate(0,0);
    std::cerr<<"branches "<<branches;
    for(int i=8;i<=18;i++)std::cerr<<" "<<totals[i]<<"/"<<orbits[i];
    std::cerr<<"\n";
}
