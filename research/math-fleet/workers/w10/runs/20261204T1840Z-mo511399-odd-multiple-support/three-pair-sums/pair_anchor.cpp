#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <numeric>
#include <unordered_map>
#include <vector>

using i64=std::int64_t;
struct KeyHash {
    std::size_t operator()(const std::array<i64,3>& a)const noexcept {
        return (static_cast<std::size_t>(a[0])*0x9e3779b185ebca87ULL+a[1])*0x85ebca77ULL+a[2];
    }
};
bool square(i64 x) {
    if (x<=0) return false;
    constexpr std::uint64_t mask=0x0202021202030213ULL;
    if (!((mask>>(x%64))&1ULL)) return false;
    auto y=static_cast<i64>(std::sqrt(static_cast<long double>(x)));
    while ((y+1)*(y+1)<=x) ++y;
    while (y*y>x) --y;
    return y*y==x;
}
int main(int argc,char** argv){
    if(argc<4||argc>6) return 1;
    const int M=std::atoi(argv[1]);
    const int H=std::atoi(argv[3]),lo=std::atoi(argv[2]);
    const int min_marks=argc>=5?std::atoi(argv[4]):2;
    if(min_marks<1||min_marks>3)return 1;
    std::unordered_map<std::array<i64,3>,i64,KeyHash> watch;
    if(argc==6) {
        std::ifstream in(argv[5]);
        std::array<i64,3>a;
        i64 x;
        while(in>>a[0]>>a[1]>>a[2]>>x)watch[a]=x;
        if(watch.empty())return 3;
    }
    if((M!=1&&M!=2)||lo<1||H<lo||H>1000000000) return 2;
    std::array<i64,4> counts{};
    for(int start=lo;start<=H;start+=64000) {
        const int end=std::min(start+63999,H);
        std::vector<std::vector<int>> ks(end-start+1);
        const int kmax=static_cast<int>(std::sqrt(static_cast<double>(end)))+M+1;
        for(int k=-kmax;k<=kmax;++k) {
            if(k==0||(M==2&&k%2==0)) continue;
            const i64 m=static_cast<i64>(k)*k,base=M*k;
            const i64 lowest=std::max<i64>(start,m+base);
            const i64 first=lowest+((base-lowest)%m+m)%m;
            for(i64 D=first;D<=end;D+=m)
                ks[D-start].push_back(k);
        }
        for(int D=start;D<=end;++D) {
            const auto &K=ks[D-start];
            for(std::size_t i=0;i<K.size();++i)
            for(std::size_t j=0;j<i;++j)
            for(std::size_t l=0;l<j;++l) {
                const std::array<i64,3> k{K[i],K[j],K[l]};
                const std::array<i64,3> a{(D-M*k[0])/(k[0]*k[0]),
                    (D-M*k[1])/(k[1]*k[1]),(D-M*k[2])/(k[2]*k[2])};
                if(a[0]==a[1]||a[0]==a[2]||a[1]==a[2])continue;
                if(!watch.empty()) {
                    const i64 g=std::gcd(a[0],std::gcd(a[1],a[2]));
                    std::array<i64,3> normalized{a[0]/g,a[1]/g,a[2]/g};
                    std::sort(normalized.begin(),normalized.end());
                    auto it=watch.find(normalized);
                    if(it!=watch.end()&&it->second!=g*4*D/(M*M))
                        std::cout<<M<<' '<<D<<' '<<k[0]<<' '<<k[1]<<' '<<k[2]<<" 0\n";
                    continue;
                }
                int mask=0;
                for(int r=0;r<3;r++){
                    const i64 x=(k[(r+1)%3]+k[(r+2)%3])/M;
                    if(x>0&&square(k[r]*k[r]+(D-M*k[r])*x)) mask|=1<<r;
                }
                const int good=__builtin_popcount(static_cast<unsigned>(mask));
                ++counts[good];
                if(good>=min_marks) {
                    std::cout<<M<<' '<<D<<' '<<k[0]<<' '<<k[1]<<' '<<k[2]<<' '<<mask<<'\n';
                }
            }
        }
    }
    std::cerr<<"counts "<<counts[0]<<' '<<counts[1]<<' '<<counts[2]<<' '<<counts[3]<<'\n';
}
