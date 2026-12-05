#include "QuarterBounds.hpp"
#include <cassert>
#include <set>
#include <unordered_map>
using Wide = uint64_t;

Wide spread(Wide x){
    x=(x|(x<<16)) & 0x0000FFFF0000FFFFull;
    x=(x|(x<<8)) & 0x00FF00FF00FF00FFull;
    x=(x|(x<<4)) & 0x0F0F0F0F0F0F0F0Full;
    x=(x|(x<<2)) & 0x3333333333333333ull;
    return (x|(x<<1)) & 0x5555555555555555ull;
}

// The even-step rows were already checked in each quarter. An odd-step row
// across the two quarters is visible in this 45-position packed word.
bool mixedFree(Wide mask){
    for(int d=1;d<=14;d+=2) if(mask&(mask>>d)&(mask>>(2*d))&(mask>>(3*d))) return false;
    return true;
}

class FreeSubsets {
    const std::vector<uint8_t>& caps;
    std::unordered_map<uint64_t,std::vector<Wide>> cache;
    void list(Mask selected, Mask remaining, int need, std::vector<Wide>& out){
        if(!need) {out.push_back(spread(selected));return;}
        if(caps[remaining]<need) return;
        Mask point=remaining&-remaining;
        if(!point)return;
        remaining^=point;
        if(caps[selected|point]==std::popcount(selected)+1)
            list(selected|point,remaining,need-1,out);
        list(selected,remaining,need,out);
    }
public:
    explicit FreeSubsets(const std::vector<uint8_t>& c):caps(c){}
    const std::vector<Wide>& get(Mask mask,int count){
        uint64_t k=(uint64_t(mask)<<5)|count;
        auto [it,fresh]=cache.try_emplace(k);
        if(fresh)list(0,mask,count,it->second);
        return it->second;
    }
};

struct Ranked {Mask x,y;int bound;};
int main(int argc,char**argv){
    if(argc!=4){std::cerr<<"usage: biclique_exact fibers.tsv exact-masks.tsv residual-closures.tsv\n";return 2;}
    std::ifstream file(argv[1]);std::ofstream witnesses(argv[2]),residual(argv[3]);
    if(!file||!witnesses||!residual)return 3;
    auto caps=quarterCaps();assert(caps.back()==14 && caps[(1u<<rightWidth)-1]==13);
    std::vector<int> marks(1u<<rightWidth);int generation=0;std::string line;
    std::cout<<"even\tclosures\tuniform\tquarter\tabove17\tsharp\twitness_count\n";
    witnesses<<"even\todd\n";residual<<"even\tallowed1\tallowed3\tquarter\tsharp\twitness\n";
    while(std::getline(file,line)){
        std::istringstream in(line);Wide even=0;if(!(in>>even)||std::popcount(even)!=23)return 4;
        std::vector<Ranked> ranks;int uniform=0,quarter=0;int above=0;
        for(auto [x,y]:closureMasks(even,++generation,marks)){
            int upper=caps[x]+caps[y];
            uniform=std::max(uniform,std::min(14,std::popcount(x))+std::min(13,std::popcount(y)));
            quarter=std::max(quarter,upper);above+=(upper>17);ranks.push_back({x,y,upper});
        }
        std::sort(ranks.begin(),ranks.end(),[](auto a,auto b){return a.bound>b.bound;});
        // Any pure first quarter can realize 14 regardless of the fixed even word.
        int best=14;std::set<Wide> optimal;FreeSubsets subsets(caps);
        for(auto [x,y,upper]:ranks){
            if(upper<best)break;
            const int threshold=(upper>17)?0:best;
            for(int t=upper;t>=threshold;--t){
                bool found=false;Wide sample=0;
                for(int i=std::max(0,t-caps[y]);i<=std::min<int>(t,caps[x]);++i){
                    const auto& a=subsets.get(x,i);const auto& b=subsets.get(y,t-i);
                    for(Wide l:a)for(Wide r:b){Wide word=l|(r<<1);
                        if(!mixedFree(word)) continue;
                        found=true;sample=word;
                        if(t>best){best=t;optimal.clear();}
                        if(t==best) optimal.insert(word);
                    }
                }
                if(found){if(upper>17)residual<<even<<'\t'<<x<<'\t'<<y<<'\t'<<upper<<'\t'<<t<<'\t'<<sample<<'\n';break;}
            }
        }
        if(optimal.empty() || best<14)return 5;
        for(Wide o:optimal)witnesses<<even<<'\t'<<o<<'\n';
        std::cout<<even<<'\t'<<ranks.size()<<'\t'<<uniform<<'\t'<<quarter<<'\t'<<above<<'\t'<<best<<'\t'<<optimal.size()<<'\n';
    }
}
