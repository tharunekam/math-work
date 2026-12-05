#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>

using i64 = std::int64_t;
using i128 = __int128_t;

static i64 root(i128 n) {
    i64 value = static_cast<i64>(std::sqrt(static_cast<long double>(n)));
    while (i128(value)*value > n) --value;
    while (i128(value+1)*(value+1) <= n) ++value;
    return value;
}

static std::string decimal(i128 value) {
    if (!value) return "0";
    std::string text;
    while(value>0) {text.push_back('0'+static_cast<int>(value%10));value/=10;}
    std::reverse(text.begin(),text.end());
    return text;
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const int first = std::atoi(argv[1]), last = std::atoi(argv[2]);
    if (first < 2 || first > last || last > 10000000) return 2;
    std::vector<int> prime(last+1);
    for (int p=2; p<=last; ++p) if (!prime[p]) {
        for (int j=p; j<=last; j+=p) if (!prime[j]) prime[j]=p;
    }
    i64 branches=0, square_discriminants=0, emitted=0;
    for(i64 v=first; v<=last; ++v) {
        const i128 target=2*i128(v)*v*v;
        const i64 sum=2-4*v;
        std::vector<std::pair<i64,int>> factors;
        int q=static_cast<int>(v);
        int two=1;
        while (q%2==0) {two+=3; q/=2;}
        factors.emplace_back(2,two);
        while(q>1) {
            int p=prime[q],e=0;
            while (q%p==0) {q/=p; e+=3;}
            factors.emplace_back(p,e);
        }
        std::vector<i64> ds{1};
        for(auto [p,e]:factors) {
            const std::size_t n=ds.size();
            for(std::size_t i=0; i<n; ++i) {
                i64 d=ds[i];
                for(int k=0; k<e && d<=2*v/p; ++k) {d*=p; ds.push_back(d);}
            }
        }
        std::set<std::array<i64,3>> emitted_here;
        for(const i64 d0:ds) {
            if (i128(d0)*d0*d0>target) continue;
            for(i64 d:{-d0,d0}) {
                if ((d*(d-2))%v) continue;
                ++branches;
                i128 uv=-target/d;
                i64 two_sum=sum-d;
                i128 disc=i128(two_sum)*two_sum-4*uv;
                if (disc<0) continue;
                i64 r=root(disc);
                if (i128(r)*r!=disc || (two_sum+r)%2) continue;
                ++square_discriminants;
                std::array<i64,3> z{d,(two_sum-r)/2,(two_sum+r)/2};
                if (std::abs(z[1])<d0 || std::abs(z[2])<d0) continue;
                std::sort(z.begin(),z.end());
                if(z[0]==z[1] || z[1]==z[2]) continue;
                if (!emitted_here.insert(z).second) continue;
                i128 pair=i128(z[0])*z[1]+i128(z[1])*z[2]+i128(z[2])*z[0];
                if (pair%v) continue;
                i64 b=5*v-3-static_cast<i64>(pair/v);
                if(b<=1) continue;
                std::array<i64,4> marks{v-1,0,0,0};
                bool ok=true;
                for(int i=0;i<3;++i) {
                    i128 a=i128(z[i])*(z[i]-2);
                    if (a%v) {ok=false; break;}
                    marks[i+1]=v-1+2*z[i]+static_cast<i64>(a/v);
                }
                if(!ok) continue;
                std::sort(marks.begin(),marks.end());
                if(marks[0]<=0 || std::adjacent_find(marks.begin(),marks.end())!=marks.end()) continue;
                std::cout<<v<<" "<<b<<" "<<decimal(1+i128(v)*b);
                for(auto n:z)std::cout<<" "<<n;
                for(auto n:marks)std::cout<<" "<<n;
                std::cout<<"\n";
                ++emitted;
            }
        }
    }
    std::cerr<<"v="<<first<<".."<<last<<" tested="<<branches
             <<" square_discriminants="<<square_discriminants<<" models="<<emitted<<"\n";
}
