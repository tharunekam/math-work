// Export every native marked carrier surviving the frozen D112 host census.
// The export imposes no additional chosen point, pencil, or maximal weight.
#define W102_NATIVE_STAR_LIBRARY
#include "screen-maximal-short-native.cpp"

int main(int argc,char** argv) {
    if(argc!=8)throw std::runtime_error("expected census inputs, --joint-hosts, output");
    if(frozenJointCensus(7,argv))return 1;
    NativeDomains groups;AxisHosts hostsAt;collectFrozenNativeGeometry(groups,hostsAt);
    std::ofstream out(argv[7]);
    out<<"group\thost\tquad\n";
    for(const auto& [group,domain]:groups)for(int host:domain)for(int quad:pool[host].masks)
        out<<group<<'\t'<<host<<'\t'<<quad<<'\n';
    if(!out)throw std::runtime_error("incomplete native mark export");
    return 0;
}
