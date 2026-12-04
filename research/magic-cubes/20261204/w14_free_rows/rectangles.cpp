// Enumerate the primitive four-root rectangles eligible for mixed traces 2,3.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using i64 = std::int64_t;
struct Entry { i64 sum; int low,high; };
int main(int argc,char** argv) {
    if (argc!=2) return 1;
    int bound=std::stoi(argv[1]), n=bound;
    auto cube=[](i64 x){return x*x*x;};
    while (cube(n+1)<2*cube(bound)) ++n;
    std::vector<i64> cubes(n+1);
    for (int i=0;i<=n;i++) cubes[i]=cube(i);
    const i64 limit=2*cubes[n]+1, width=limit/192+1;
    i64 pairs=0, collisions=0, outputs=0;
    for (i64 start=0;start<limit;start+=width) {
        std::vector<Entry> entries;
        for (int high=1;high<=n;high++) {
            auto begin=cubes.begin()+1,end=cubes.begin()+high;
            auto lo=std::lower_bound(begin,end,start-cubes[high]);
            auto hi=std::lower_bound(lo,end,start+width-cubes[high]);
            for (auto it=lo;it<hi;it++) entries.push_back({*it+cubes[high],int(it-cubes.begin()),high});
        }
        pairs+=entries.size();
        std::sort(entries.begin(),entries.end(),[](auto x,auto y){return x.sum<y.sum;});
        for (size_t i=0;i<entries.size();i++) {
            for (size_t j=i+1;j<entries.size()&&entries[j].sum==entries[i].sum;j++) {
                collisions++;
                auto P=entries[i],Q=entries[j];
                if (std::gcd(std::gcd(P.low,P.high),std::gcd(Q.low,Q.high))!=1) continue;
                for (int side=0;side<2;side++,std::swap(P,Q)) {
                    for (int c : {P.low,P.high}) for (int r : {Q.low,Q.high}) {
                        int h=P.low+P.high-c,b=Q.low+Q.high-r;
                        if (r>=c||c>bound||2*cubes[b]<=cubes[c]||cubes[b]>=2*cubes[c]) continue;
                        std::cout<<b<<' '<<c<<' '<<h<<' '<<r<<'\n';
                        outputs++;
                    }
                }
            }
        }
    }
    if (pairs!=i64(n)*(n-1)/2) return 2;
    std::cerr<<"bound "<<bound<<" root cap "<<n<<" pairs "<<pairs<<" collisions "<<collisions<<" primitive orientations "<<outputs<<'\n';
}
