// Each possible triple belongs to its smallest newly admitted slope.
#include "squareclass.hpp"
#include <chrono>
int main() {
    u32 H,L,first_new,last_new,chunk;
    if(!(std::cin>>L>>H>>first_new>>last_new>>chunk) || L>=H || H>10000000 ||
       first_new<=L || last_new>H || first_new>last_new || chunk==0) return 2;
    std::array<u64,4> marks;
    for(auto& x:marks) if(!(std::cin>>x)||!x||x>4000000) return 2;
    std::vector<u64> extra;
    for(u64 v;std::cin>>v;) {
        if(!v || v>2000000000) return 2;
        extra.push_back(v);
    }
    std::sort(extra.begin(),extra.end());
    extra.erase(std::unique(extra.begin(),extra.end()),extra.end());
    std::vector<u64> slopes(H+1);
    for(u32 i=1;i<=H;++i) slopes[i]=i;
    for(auto v:extra) if(v>H) slopes.push_back(v);
    std::vector<bool> is_new(slopes.size());
    for(u32 i=L+1;i<=H;++i)is_new[i]=true;
    for(auto v:extra)if(v<=H)is_new[v]=false;
    std::vector<u64> pivot(H+1);
    for(auto x:{marks[0],marks[1]})add_pivots(x,H,pivot);
    std::vector<Character> characters;
    for(auto p:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59})characters.emplace_back(p);
    std::vector<u64> signatures(slopes.size());
    for(u32 i=1;i<slopes.size();++i)for(auto x:marks) {
        auto n=slopes[i]*x+1;
        for(const auto& chi:characters)signatures[i]=(signatures[i]<<1)|chi(n);
    }
    Table table(signatures);
    std::cout<<"setup "<<slopes.size()-1<<' '<<std::count(is_new.begin(),is_new.end(),true)<<std::endl;
    u64 pairs=0,collisions=0,starts=0,unrestricted=0;
    u32 begin=first_new;
    for(u32 i=first_new;i<=last_new;++i) {
        if(is_new[i]){
            ++starts;
            u64 step=pivot[i];
            if(!step)++unrestricted;
            auto meet=[&](u32 j){
                if(j==i || (is_new[j]&&j<i))return;
                ++pairs;
                u64 key=signatures[i]^signatures[j];
                for(u32 z=table.first[table.slot(key)];z;z=table.next[z]){
                    if(z==i||z==j||(is_new[z]&&z<i))continue;
                    // With two qualifying partners, the smaller one emits the hit.
                    if(z<j && (!step || slopes[z]%step==slopes[i]%step))continue;
                    std::array<u64,3> abc={slopes[i],slopes[j],slopes[z]};
                    std::sort(abc.begin(),abc.end());++collisions;
                    std::cout<<"hit "<<i<<' '<<abc[0]<<' '<<abc[1]<<' '<<abc[2]<<std::endl;
                }
            };
            auto gap=step?step:1;
            auto j0=step?(slopes[i]%step):1;
            if(j0==0)j0=gap;
            for(u64 j=j0;j<=H;j+=gap)meet(static_cast<u32>(j));
            for(u32 j=H+1;j<slopes.size();++j)if(!step || slopes[j]%step==slopes[i]%step)meet(j);
        }
        if(i==last_new || i-begin+1==chunk){
            std::cout<<"done "<<begin<<' '<<i<<' '<<starts<<' '<<pairs<<' '<<collisions<<' '<<unrestricted<<std::endl;
            starts=pairs=collisions=unrestricted=0;begin=i+1;
        }
    }
}
