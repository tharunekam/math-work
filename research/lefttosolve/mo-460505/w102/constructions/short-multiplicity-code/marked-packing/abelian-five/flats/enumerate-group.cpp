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
static Bits parts[32][4][256];
static Bits translate(Bits x,int d){return parts[d][0][x&255]|parts[d][1][(x>>8)&255]|parts[d][2][(x>>16)&255]|parts[d][3][x>>24];}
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
    for(int g=0;g<32;++g){
        int image[32];for(int &v:image)if(!(std::cin>>v)||v<0||v>=32)return 2;
        for(int i=0;i<4;i++)for(int b=1;b<256;b++){
            int k=__builtin_ctz(b);parts[g][i][b]=parts[g][i][b^(1<<k)] | (Bits(1)<<image[i*8+k]);
        }
    }
    for(int i=0;i<72;i++){Bits b;if(!(std::cin>>b)||size(b)!=4)return 2;blocks.push_back(b);}
    std::sort(blocks.begin(),blocks.end());blocks.erase(std::unique(blocks.begin(),blocks.end()),blocks.end());
    if(blocks.size()!=72)return 2;
    enumerate(0,0);
    std::cerr<<"branches "<<branches;
    for(int i=8;i<=18;i++)std::cerr<<" "<<totals[i]<<"/"<<orbits[i];
    std::cerr<<"\n";
}
