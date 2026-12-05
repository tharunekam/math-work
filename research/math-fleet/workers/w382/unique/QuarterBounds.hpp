#pragma once
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using Mask = uint32_t;
constexpr int leftWidth = 23, rightWidth = 22;

// caps[M] is the size of a largest progression-free subset of M.  It is
// computed before every state that depends on it, by removing one point.
std::vector<uint8_t> quarterCaps() {
    std::vector<Mask> ending[leftWidth];
    for (int i=3;i<leftWidth;++i) for (int d=1;3*d<=i;++d)
        ending[i].push_back((1u<<(i-d))|(1u<<(i-2*d))|(1u<<(i-3*d)));
    std::vector<uint8_t> caps(1u<<leftWidth);
    for(Mask m=1;m<caps.size();++m){
        unsigned i=std::bit_width(m)-1;
        Mask rest=m^(1u<<i);
        int next=caps[rest]+1;
        if(next==std::popcount(m)){
            bool ok=true;
            for(auto row:ending[i]) if((rest&row)==row){ok=false;break;}
            if(ok){caps[m]=next;continue;}
            caps[m]=next-1;continue;
        }
        int best=next-1;
        for(Mask bits=rest;bits;bits&=bits-1){
            Mask point=bits&-bits;
            if(caps[m^point]==next){best=next;break;}
        }
        caps[m]=best;
    }
    return caps;
}

struct Closure { Mask left, right; };
std::vector<Closure> closureMasks(uint64_t even, int generation, std::vector<int>& marks) {
    const Mask full=(1u<<rightWidth)-1;
    Mask neighbors[leftWidth];std::fill(neighbors,neighbors+leftWidth,full);
    for(int d=1;3*d<90;d+=2) for(int a=0;a+3*d<90;++a){
        bool compatible=true;int x=-1,y=-1;
        for(int j=0;j<4;++j){int index=a+j*d;
            if(index%2==0 && ((even>>(index/2))&1)==0) compatible=false;
            if(index%4==1)x=index/4;
            if(index%4==3)y=index/4;
        }
        if(compatible) neighbors[x]&=~(1u<<y);
    }
    std::vector<Mask> closures{full};marks[full]=generation;
    for(Mask nb:neighbors){
        auto before=closures.size();
        for(size_t j=0;j<before;++j){Mask y=closures[j]&nb;
            if(marks[y]!=generation){marks[y]=generation;closures.push_back(y);}
        }
    }
    std::vector<Closure> out;
    out.reserve(closures.size());
    for(Mask y:closures){
        Mask x=0;
        for(int i=0;i<leftWidth;++i) if((y&~neighbors[i])==0) x|=1u<<i;
        out.push_back({x,y});
    }
    return out;
}
