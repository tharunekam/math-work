#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <tuple>
#include <utility>
#include <vector>
using u64 = std::uint64_t;
u64 cube(u64 n) {return n*n*n;}
int main(int argc,char**argv) {
    int H=std::stoi(argv[1]);
    if (H<2 || H>1000) return 1;
    std::vector<std::pair<int,int>> vs;
    for (int b=1;b<=H;++b)
        for (int a=b+1;a<=H;++a)
            if(std::gcd(a,b)==1) vs.emplace_back(a,b);
    std::vector<u64> cubes;
    for(u64 i=0;i<=2*u64(H)*H;++i) cubes.push_back(cube(i));
    std::ofstream out(argv[2]);u64 edges=0;
    for(int i=0;i<int(vs.size());++i) {
        auto [a,b]=vs[i];
        for (int j=0;j<i;++j) {
            auto [c,d]=vs[j];
            const auto G=std::gcd(b,d);
            const u64 den=u64(b)*(d/G);
            const u64 N=cube(u64(a)*(d/G))+cube(u64(c)*(b/G))-cube(den);
            if (!std::binary_search(cubes.begin(),cubes.end(),N)) continue;
            ++edges;
            if (u64(a)*d<u64(c)*b) out<<a<<' '<<b<<' '<<c<<' '<<d<<'\n';
            else out<<c<<' '<<d<<' '<<a<<' '<<b<<'\n';
        }
    }
    std::cout<<vs.size()<<" vertices, "<<u64(vs.size())*(vs.size()-1)/2<<" pairs, "<<edges<<" edges\n";
}
