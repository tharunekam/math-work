#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

struct Hit { int epoch = -1; int first = 0; int second = -1; };
struct Pair { int x, u, v, ratio; };

int main() {
    constexpr int q = 65536, N = 65535, polynomial = 65581;
    std::vector<int> exponential(N), logarithm(q);
    int value=1;
    for (int i=0;i<N;++i) {
        if (!value || (i && value==1)) return 1;
        exponential[i]=value;logarithm[value]=i;
        value<<=1;if (value&q) value^=polynomial;
    }
    if (value!=1) return 2;
    std::vector<Pair> inputs;
    for (int x=2;x<q;x+=2) {
        int u=logarithm[x],v=logarithm[x^1];
        inputs.push_back({x,u,v,(u-v+N)%N});
    }
    std::ofstream output("smooth-mod65535.csv");
    std::ofstream misses("smooth-mod65535-missing.txt");
    output<<"residue,output,x1,x2,x3\n";
    std::vector<Hit> buckets(q);int successes=0,missing=0;
    for (int d=0;d<N;++d) {
        buckets[1]={d,0,-1};
        bool done=false;
        for (auto pair : inputs) {
            if (uint64_t(pair.ratio)*(d+N-1)%N==0) continue;
            int y=exponential[uint64_t(pair.u)*d%N]^exponential[uint64_t(pair.v)*d%N];
            auto &h=buckets[y];
            if (h.epoch!=d) {h={d,pair.x,-1};continue;}
            if (h.second<0) {h.second=pair.x;continue;}
            output<<d<<','<<y<<','<<h.first<<','<<h.second<<','<<pair.x<<'\n';
            done=true;break;
        }
        if (done) ++successes;else {++missing;misses<<d<<'\n';}
    }
    std::cout<<"residues checked "<<N<<" successful "<<successes<<" missing "<<missing<<'\n';
}
