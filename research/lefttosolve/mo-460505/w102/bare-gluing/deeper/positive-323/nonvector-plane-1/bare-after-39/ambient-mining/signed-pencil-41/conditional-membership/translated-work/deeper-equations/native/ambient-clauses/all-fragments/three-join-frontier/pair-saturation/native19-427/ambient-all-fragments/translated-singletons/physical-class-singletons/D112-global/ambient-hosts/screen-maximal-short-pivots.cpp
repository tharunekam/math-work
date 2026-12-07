// Compile next to the two original joint-host census sources.
// All pairs in a reported neighborhood arise in the same surviving local pattern.
#define main frozenJointCensus
#include "enumerate-host-domain.cpp"
#undef main

using AxisSet = std::bitset<1093>;
int main(int argc,char** argv) {
    if(argc!=8 || std::string(argv[6])!="--joint-hosts")
        throw std::runtime_error("usage: pivot-census mask.bin signed.txt domain.u16 carriers.u16 forced.txt --joint-hosts pivots.tsv");
    if(frozenJointCensus(7,argv)!=0) return 1;
    std::array<AxisSet,1093> neighbors,covered;
    std::array<std::array<std::uint8_t,4>,468> shorts{};
    std::array<int,1093> physical{};
    for(int p=1;p<N;++p) if(rep[p]==p) physical[proj[p]]=p;
    for(int t=0;t<468;++t) {
        int size=0;
        for(int j=0;j<13;++j) if(patterns[t].shortMask&(1<<j))
            shorts[t][size++]=j;
        if(size!=4) throw std::runtime_error("short count is not four");
    }
    for(const auto& host:candidates) if(host.types.any()) {
        for(int t=0;t<468;++t) if(host.types[t]) {
            const auto& four=shorts[t];
            for(auto i:four) for(auto j:four)
                neighbors[proj[host.axes[i]]].set(proj[host.axes[j]]);
        }
    }
    std::array<unsigned,1093> hostCounts{};
    for(const auto& host:candidates) if(host.types.any()) {
        AxisSet possible;
        for(int t=0;t<468;++t) if(host.types[t]) {
            const auto& four=shorts[t];
            AxisSet subset=neighbors[proj[host.axes[four[0]]]];
            for(int j=1;j<4;++j) subset&=neighbors[proj[host.axes[four[j]]]];
            possible|=subset;
        }
        for(int p:host.axes) covered[proj[p]]|=possible;
        for(int p=0;p<1093;++p) if(possible[p]) ++hostCounts[p];
    }
    AxisSet anchors;
    for(int p=0;p<1093;++p) {
        int a=physical[p];
        if(fixedSum[a]==0 || forcedPlane[a]==0) anchors.set(p);
    }
    std::ofstream result(argv[7]);
    result<<"axis\tclosed_neighbors\trequired_short_neighbors\tavailable_required\tpossible_hosts\tcovered_axes\tfirst_missing_axis\n";
    for(int p=0;p<1093;++p) {
        int seen=0,missing=-1;
        for(int q=0;q<1093;++q) {
            if(covered[q][p]) ++seen;
            else if(missing<0) missing=physical[q];
        }
        result<<physical[p]<<'\t'<<neighbors[p].count()<<'\t'<<anchors.count()<<'\t'
              <<(neighbors[p]&anchors).count()<<'\t'<<hostCounts[p]<<'\t'
              <<seen<<'\t'<<missing<<'\n';
    }
    if(!result) throw std::runtime_error("failed to write entire pivot census");
}
