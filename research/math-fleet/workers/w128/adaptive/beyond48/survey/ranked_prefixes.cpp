// Measure a rank-pruned left-side enumeration in exactly the 45-position geometry.
#define main suffix_original_main
#include "fast_suffix.cpp"
#undef main
std::uint64_t solutions=0;
void enumerate(W prior,U available,int need) {
    ++nodes;
    if(need==0){++solutions;return;}
    if(std::popcount(available)<need)return;
    for(const auto& p:partitions) {
        int total=0;for(U x:p)total+=rank15[extract(available,x)];
        if(total<need)return;
    }
    while(std::popcount(available)>=need){
        int i=std::countr_zero(available);U b=U{1}<<i;available^=b;U rest=available;
        for(const auto& e:edges[i])if((prior&e.earlier)==e.earlier)rest&=~e.last;
        enumerate(prior|(W{b}<<45),rest,need-1);
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 2;init();int k=std::stoi(argv[1]);enumerate(0,all,k);
    std::cout<<"{\"size\":"<<k<<",\"solutions\":"<<solutions<<",\"prefix_nodes\":"<<nodes<<"}\n";
}
