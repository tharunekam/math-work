#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

// A separate rank-first loop. Unsigned overflow is exact reduction modulo 2^64.
int main() {
    constexpr int maximum = 1000000;
    std::vector<std::uint64_t> unit(maximum + 3, 1);
    std::vector<int> permitted_minimum(maximum + 1, 0), rank(maximum + 1, 0);
    std::vector<int> tests(maximum + 1, 0);
    for (unsigned n = 1; n < unit.size(); ++n)
        unit[n] = unit[n-1] * (n >> std::countr_zero(n));
    for (unsigned r = 3; r <= maximum; r = 2*r+1) {
        const int moving_limit = r < 25 ? std::min(maximum,(1 << r)-1) : maximum;
        for (int d=r; d<=moving_limit; ++d) {
            const auto diff = unit[d+2]-unit[r];
            if (diff==0) throw std::runtime_error("precision not sufficient");
            const int m=std::countr_zero(diff)-std::min(std::countr_zero(r+1),std::countr_zero(unsigned(d+3)));
            ++tests[d];
            if (m>permitted_minimum[d]) {permitted_minimum[d]=m; rank[d]=r;}
        }
    }
    int high=0, at=0, rank_at=0, all=0;
    long long total=0;
    for(int d=1;d<=maximum;++d) {
        if (permitted_minimum[d]>high) {high=permitted_minimum[d];at=d;rank_at=rank[d];}
        all+=(permitted_minimum[d]==0);total+=tests[d];
        if(d==100 || d==1000 || d==10000 || d==100000 || d==1000000)
            std::cout<<d<<" "<<high<<" "<<at<<" "<<rank_at<<" "<<all<<" "<<total<<"\n";
    }
}
