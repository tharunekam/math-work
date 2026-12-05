// Enumerate links at a support vertex of the 9-tetrahedral odd cycle in a closed 33-facet carrier.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using Bits=unsigned __int128;
int first(Bits x){auto l=std::uint64_t(x);return l?std::countr_zero(l):64+std::countr_zero(std::uint64_t(x>>64));}
int count(Bits x){return std::popcount(std::uint64_t(x))+std::popcount(std::uint64_t(x>>64));}
struct Scan{
    std::array<int,56> target{},degree{};
    std::array<Bits,56> containing{};
    std::array<std::array<int,4>,70> sides{};
    std::array<int,256> id{};
    std::vector<int> tets,active;std::vector<std::array<int,70>> perms;
    std::set<Bits> seen;std::uint64_t visits=0,solutions=0;
    void init(){
        int n=0;for(unsigned r=0;r<256;++r)if(std::popcount(r)==3){id[r]=n;
            target[n++]=(std::popcount(r&3u)==1&&std::popcount(r&28u)==2)?3:2;}
        for(unsigned t=0;t<256;++t)if(std::popcount(t)==4){int i=tets.size(),j=0;tets.push_back(t);
            for(unsigned b=t;b;b&=b-1){int r=id[t^(b&-b)];sides[i][j++]=r;containing[r]|=Bits(1)<<i;}}
        std::array<int,8> v{0,1,2,3,4,5,6,7};
        do{do{do{std::array<int,70> p{};
            for(int j=0;j<70;++j){int t=0;for(int i=0;i<8;++i)if(tets[j]>>i&1)t|=1<<v[i];
                p[j]=std::lower_bound(tets.begin(),tets.end(),t)-tets.begin();}
            perms.push_back(p);
        }while(std::next_permutation(v.begin()+5,v.end()));}while(std::next_permutation(v.begin()+2,v.begin()+5));}while(std::next_permutation(v.begin(),v.begin()+2));
    }
    void emit(){
        ++solutions;Bits key=~Bits(0);
        for(const auto&p:perms){Bits k=0;for(int j:active)k|=Bits(1)<<p[j];key=std::min(key,k);}
        if(seen.insert(key).second){for(Bits k=key;k;k&=k-1)std::cout<<tets[first(k)]<<" ";std::cout<<"\n";}
    }
    void search(Bits available){
        ++visits;int left=19-active.size(),sum=0,best=100;Bits candidates=0;
        if(count(available)<left)return;
        for(int r=0;r<56;++r){
            int need=(target[r]==3||degree[r])?target[r]-degree[r]:0;
            if(!need)continue;
            Bits opts=containing[r]&available;int n=count(opts);if(n<need)return;
            sum+=need;if(n-need<best){best=n-need;candidates=opts;}
        }
        if(sum>4*left)return;
        if(!left){if(!sum)emit();return;}
        if(!sum)candidates=available;
        while(candidates){int j=first(candidates);Bits bit=Bits(1)<<j;candidates^=bit;available^=bit;
            Bits next=available;for(int r:sides[j])if(++degree[r]==target[r])next&=~containing[r];
            active.push_back(j);search(next);active.pop_back();for(int r:sides[j])--degree[r];}
    }
};
int main(){Scan s;s.init();s.search((Bits(1)<<70)-1);
 std::cerr<<"visits "<<s.visits<<" labelled "<<s.solutions<<" isotypes "<<s.seen.size()<<"\n";}
