// Deduplicate tetrahedra families up to vertex permutation by complete search
// within intrinsic degree and pair-degree classes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>

using Columns = std::array<unsigned char,10>;
using Signature = std::array<int,8>;

Columns canonical(const Columns& columns) {
    std::array<Signature,8> signatures{};
    for (int v=0; v<8; ++v) {
        int k=1;
        for (int w=0; w<8; ++w) if(w!=v) {
            for (int t: columns) if ((t & (1<<v)) && (t & (1<<w))) ++signatures[v][k];
            ++k;
        }
        for (int t: columns) if(t & (1<<v)) ++signatures[v][0];
        std::sort(signatures[v].begin()+1,signatures[v].end());
    }
    std::array<int,8> ordered{0,1,2,3,4,5,6,7};
    std::sort(ordered.begin(), ordered.end(), [&](int a,int b) {
        return signatures[a]!=signatures[b] ? signatures[a]<signatures[b] : a<b;
    });
    std::vector<std::pair<int,int>> groups;
    for (int i=0; i<8;) {
        int j=i+1;while(j<8 && signatures[ordered[i]]==signatures[ordered[j]]) ++j;
        if(j-i>1) groups.emplace_back(i,j);
        i=j;
    }
    Columns best;best.fill(255);
    for (;;) {
        std::array<int,8> relabel{};
        for(int i=0;i<8;++i)relabel[ordered[i]]=1<<i;
        Columns moved{};
        for(int j=0;j<10;++j){
            unsigned bits=columns[j];
            while(bits){int v=__builtin_ctz(bits);bits&=bits-1;moved[j]|=relabel[v];}
        }
        std::sort(moved.begin(),moved.end());
        if(moved<best)best=moved;
        bool next=false;
        for(auto [a,b]:groups)
            if(std::next_permutation(ordered.begin()+a,ordered.begin()+b)){next=true;break;}
        if(!next)break;
    }
    return best;
}

int main(){
    std::set<Columns> seen;
    std::uint64_t raw=0;
    int first;
    while(std::cin>>first){
        Columns cols{};cols[0]=first;
        for(int i=1;i<10;++i){int v;if(!(std::cin>>v))return 2;cols[i]=v;}
        ++raw;
        auto key=canonical(cols);
        if(seen.insert(key).second){
            for(int t:key)std::cout<<t<<' ';
            std::cout<<'\n';
        }
    }
    std::cerr<<"presentations="<<raw<<" isotypes="<<seen.size()<<'\n';
}
