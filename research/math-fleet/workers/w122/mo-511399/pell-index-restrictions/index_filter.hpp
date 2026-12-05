#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

struct Filter {
    unsigned m;
    std::vector<unsigned> orbit;
    std::vector<bool> squares;
    std::vector<std::vector<unsigned char>> keep;
    unsigned value(unsigned t,unsigned x) const {
        std::uint64_t a=std::uint64_t(6*t+1)*t%m;
        std::uint64_t b=std::uint64_t(12*t+3)*t%m;
        std::uint64_t c=std::uint64_t(6*t+1)*(4*t+1)%m;
        return ((1+a*x)%m)*((1+b*x)%m)*((1+c*x)%m)%m;
    }
    Filter(unsigned p,unsigned L):m(p),squares(p){
        unsigned t=0,w=3%p;
        do{
            orbit.push_back(t);unsigned next=(34*w+p-t+4)%p;t=w;w=next;
        }while((t!=0 || w!=3%p) && orbit.size()<=L);
        if(t!=0 || w!=3%p || L%orbit.size()!=0){orbit.clear();return;}
        for(std::uint64_t z=0;z<p;++z)squares[z*z%p]=true;
        if(m<=277){
            keep.resize(p);
            for(unsigned r:orbit)if(keep[r].empty()){
                keep[r].resize(p);
                for(unsigned x=0;x<p;++x)keep[r][x]=squares[value(r,x)];
            }
        }
    }
    bool accepts(unsigned t,unsigned x) const{
        unsigned r=x%m;return keep.empty()?squares[value(t,r)]:keep[t][r];
    }
};
