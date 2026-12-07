#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>

using U=std::uint64_t;
using W=__uint128_t;
U mulmod(U a,U b,U m) {return static_cast<U>(W(a)*b%m);}
U power(U a,unsigned e,U m) {
    U z=1;
    while(e) {if(e&1)z=mulmod(z,a,m);a=mulmod(a,a,m);e/=2;}
    return z;
}
int main(int argc,char**argv) {
    if(argc!=4)return 2;
    std::ifstream in(argv[1]);
    unsigned bound=std::stoul(argv[2]),w=1;
    U old=std::stoull(argv[3]);
    if(!in || bound>1000000)return 2;
    while(U(w)*w<=bound)++w;
    U f,c,last,rows=0,found=0;
    std::unordered_multimap<U,unsigned> baby;
    baby.reserve(2*w);
    while(in>>f>>c>>last) {
        if(f<=old)continue;
        ++rows;
        U d=f-10;
        baby.clear();
        U a=10*c%d;
        for(unsigned j=0;j<w;++j) {
            baby.emplace(a,j);
            a=10*a%d;
        }
        U inv10=0;
        for(unsigned k=1;k<=9;++k)
            if ((k*d+1)%10==0) {inv10=(k*d+1)/10;break;}
        if(!inv10 || 10*inv10%d!=1)return 3;
        U back=power(inv10,w,d),cur=d-1;
        for(unsigned b=0;b<=bound/w;++b) {
            auto ra=baby.equal_range(cur);
            for(auto it=ra.first;it!=ra.second;++it) {
                unsigned l=b*w+it->second;
                if(!l||l>bound)continue;
                if((mulmod(10*c,power(10,l,d),d)+1)%d!=0)return 4;
                ++found;
                std::cout<<f<<" "<<c<<" "<<last<<" "<<l<<"\n";
            }
            cur=mulmod(cur,back,d);
        }
    }
    std::cerr<<"tested_prefixes="<<rows<<" maximum_digits="<<bound<<" integer_candidates="<<found<<"\n";
}
