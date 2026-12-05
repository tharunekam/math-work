#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using U = unsigned __int128;
using Base = std::uint64_t;
using Repr = std::pair<unsigned, Base>;
U limit;
std::string decimal(U n) {
    if (!n) return "0";
    std::string s;
    while (n) {s.push_back('0'+n%10); n/=10;}
    std::reverse(s.begin(),s.end());return s;
}
// odd input h uses F_d(P)=U_(2d)(sqrt(P)); even input h uses U_d(P).
U term(bool odd, unsigned d, Base p) {
    const U m=odd?4*U(p)-2:2*U(p);
    U r=1,s=odd?m+1:m;
    if(!d) return r;
    for(unsigned j=1;j<d;j++) {
        if(s>(limit+r)/m) return limit+1;
        const U next=m*s-r;r=s;s=next;
    }
    return s;
}
Base locate(bool odd,unsigned d,U h) {
    // The floating estimate only chooses a starting point. Both bracketing
    // inequalities and final equality are decided in exact integer arithmetic.
    long double est=std::pow((long double)h,1.L/d)/(odd?4:2);
    Base p=std::max<Base>(2,(Base)est);
    while(p>2&&term(odd,d,p)>h)--p;
    while(term(odd,d,p)<h)++p;
    return term(odd,d,p)==h?p:0;
}
void report(U h,const std::vector<Repr>& a) {
    if(a.size()<3)return;
    std::cout<<decimal(h);
    for(auto [d,p]:a)std::cout<<" "<<d<<","<<p;
    std::cout<<"\n";
}
void sweep(bool odd,bool evenDegree) {
    std::map<U,std::vector<Repr>> upper;
    std::uint64_t count=0,first=0;
    const unsigned start=evenDegree?6:7;
    for(unsigned d=start;term(odd,d,2)<=limit;d+=2) {
        for(Base p=2;;p++) {
            U h=term(odd,d,p);if(h>limit)break;
            upper[h].emplace_back(d,p);++count;
        }
    }
    if(!evenDegree) {
        for(Base p=2;;p++) {
            U h=term(odd,5,p);if(h>limit)break;
            ++first;
            auto it=upper.find(h);
            const Base p3=locate(odd,3,h);
            if(!p3&&it==upper.end())continue;
            std::vector<Repr> reps{{5,p}};
            // d=1 always exists here. Its base may exceed uint64 and is
            // determined uniquely by h. The zero printed here is a placeholder.
            reps.emplace_back(1,0);
            if(p3)reps.emplace_back(3,p3);
            if(it!=upper.end()) {
                reps.insert(reps.end(),it->second.begin(),it->second.end());
                upper.erase(it);
            }
            report(h,reps);
        }
    }
    for(auto& [h,reps]:upper) {
        if(evenDegree) {
            for(unsigned d:{2U,4U})if(Base p=locate(odd,d,h))reps.emplace_back(d,p);
        } else {
            reps.emplace_back(1,0);
            if(Base p=locate(odd,3,h))reps.emplace_back(3,p);
        }
        report(h,reps);
    }
    std::cerr<<(odd?"odd":"even")<<" "<<(evenDegree?"even":"odd")<<" degrees"
             <<" upper representations "<<count<<" quintic representations "<<first<<"\n";
}
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    const unsigned power=std::stoul(argv[1]);
    if(power>37||power<3)throw std::invalid_argument("power must be 3..37");
    limit=1;for(unsigned i=0;i<power;i++)limit*=10;
    sweep(true,false);sweep(true,true);sweep(false,false);
}
