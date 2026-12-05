#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using U = std::uint64_t;
using W = unsigned __int128;

int main() {
    int bits, cellsBits, radius, rows;
    std::cin >> bits >> cellsBits >> radius >> rows;
    const int N=1<<bits, start=5*N/8, stop=7*N/8;
    struct Row { int k, cutoff; U error; };
    std::vector<Row> input(rows);
    int sink = start;
    for (auto& row : input) {
        std::cin >> row.k >> row.cutoff >> row.error;
        sink = std::min(sink, start - radius*(N >> row.k) - 10);
    }
    if (sink < 0 || rows == 0) return 1;
    const int stride=1<<(bits-cellsBits), cells=(stop-start)/stride;
    const U M=U(1)<<50;
    std::vector<U> weights(N-sink+1);
    weights.back()=U(1)<<62;
    std::vector<W> lows(cells), highs(cells,~W(0));
    int next=2;
    for (const auto& [k, cutoff, error] : input) {
        for (;next<=cutoff;++next) {
            const int p=next;
            bool prime=true;
            for (int j=2;j<=p/j;++j) if (p%j==0) {prime=false;break;}
            if (!prime) continue;
            for (int i=sink;i<=N;++i) {
                const U moved=weights[i-sink]/p;
                if (moved==0) continue;
                const int down=i-(i+p/2)/p;
                if (down==i) continue;
                weights[i-sink]-=moved;
                if (down>=sink) weights[down-sink]+=moved;
            }
        }
        for (std::size_t i=1;i<weights.size();++i) weights[i]+=weights[i-1];
        auto units = [&](int a, int b) -> U {
            if (a <= sink || b > N) std::abort();
            return a >= b ? 0 : (weights[b-sink-1] - weights[a-sink-1]) >> 12;
        };
        const int width=N>>k;
        std::array<int,3> counts{}, runs{}, streak{}, longest{};
        for (int i=0;i<cells;++i) {
            int a=start+i*stride, b=a+stride;
            U inner=0,outer=M;
            for (int j=-radius;j<radius;++j) {
                inner=std::max(inner,units(b+j*width+9,a+(j+1)*width-9));
                outer=std::min(outer,units(a+j*width-9,b+(j+1)*width+9));
            }
            lows[i]=std::max(lows[i],W(inner>error?inner-error:0)<<k);
            highs[i]=std::min(highs[i],W(std::min(M,outer+1+error))<<k);
            const std::array<int,3> ds{10,4,2};
            for (int z=0;z<3;++z) {
                const int d=ds[z];
                // Intersect [lo*d/(d+1),hi*d/(d-1)] with [M/32,32*M].
                const W numer1=std::max(32*d*lows[i],W(d+1)*M);
                const W numer2=std::min(d*highs[i],W(32)*(d-1)*M);
                if (numer1*(d-1)<=numer2*32*(d+1)) {
                    ++counts[z];
                    if (streak[z]++==0) ++runs[z];
                    longest[z]=std::max(longest[z],streak[z]);
                } else streak[z]=0;
            }
        }
        for (std::size_t i=weights.size()-1;i!=0;--i) weights[i]-=weights[i-1];
        std::cout << k;
        for (int z=0;z<3;++z) std::cout << ' ' << counts[z] << ' ' << runs[z] << ' ' << longest[z];
        std::cout << std::endl;
    }
}
