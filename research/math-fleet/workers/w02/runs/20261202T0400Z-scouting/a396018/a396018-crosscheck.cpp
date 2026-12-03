#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

int main(int argc, char** argv) {
    const int limit = argc>1 ? std::stoi(argv[1]):20000000;
    std::vector<std::uint8_t> omega(limit+5);
    for(int prime=2;prime<=limit+4;++prime) {
        if(omega[prime]) continue;
        for(int multiple=prime;multiple<=limit+4;multiple+=prime) ++omega[multiple];
    }
    int sum=omega[1]+omega[2]+omega[3]+omega[4];
    std::vector<int> first(64,-1);
    int record=2;
    for(int m=1;m<=limit;++m) {
        sum+=omega[m+4];
        const int twos = (m+4)/2-(m-1)/2;
        const int threes = (m+4)/3-(m-1)/3;
        const int distinct = sum - (twos-1) -(threes-1);
        if(first[distinct]==-1) {
            std::cout<<distinct<<" "<<m;
            if(distinct!=record+1) std::cout<<" RECORD SKIP OR NONMONOTONE";
            std::cout<<"\n";
            first[distinct]=m;
            if(distinct>record) record=distinct;
        }
        sum-=omega[m];
    }
}
