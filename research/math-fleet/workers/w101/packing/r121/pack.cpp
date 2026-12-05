#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>

struct Tile { int label, x, y, width, height; };
class Solver {
    static constexpr int bound = 256;
    int side;
    bool domino;
    std::vector<int> tiles;
    std::array<int, bound> floor{};
    std::vector<Tile> witness;
    std::uint64_t budget, nodes = 0;
    bool capped = false;

    bool search(std::uint64_t unused) {
        if (!unused) {
            return std::all_of(floor.begin(), floor.begin() + side, [&](int h) { return h == side; });
        }
        if (nodes >= budget) { capped = true; return false; }
        ++nodes;
        std::bitset<bound + 1> attainable(1);
        for (auto mask=unused; mask; mask&=mask-1) {
            int k=tiles[__builtin_ctzll(mask)];
            const int long_side = domino ? 2 * k : k + 1;
            attainable |= (attainable<<k) | (attainable<<long_side);
        }
        std::bitset<bound+1> levels;
        int xbest=-1, wbest=side+1, hbest=-1;
        for (int x=0;x<side;) {
            int h=floor[x],end=x+1;
            while(end<side && floor[end]==h) ++end;
            if (!attainable[side-h]) return false;
            levels.set(h);
            if(h<side && (x==0 || floor[x-1]>h) && (end==side || floor[end]>h)) {
                int w=end-x;
                if(!attainable[w])return false;
                if(w<wbest || (w==wbest && h>hbest)){xbest=x;wbest=w;hbest=h;}
            }
            x=end;
        }
        for(int y=0;y<side;++y) if(levels[y]) {
            for(int x=0;x<side;){
                while(x<side && floor[x]>y)++x;
                int start=x;
                while(x<side && floor[x]<=y)++x;
                if(!attainable[x-start])return false;
            }
        }
        if(xbest<0)return false;
        for(auto mask=unused;mask;mask&=mask-1) {
            int i=__builtin_ctzll(mask),k=tiles[i];
            for(int rot=0;rot<2;++rot) {
                const int long_side = domino ? 2 * k : k + 1;
                int w=rot?long_side:k,h=rot?k:long_side;
                if (w>wbest || h>side-hbest || !attainable[wbest-w])continue;
                // Transposition takes either orientation to the other at the initial corner.
                if(witness.empty() && rot)continue;
                std::fill(floor.begin()+xbest,floor.begin()+xbest+w,hbest+h);
                witness.push_back({k,xbest,hbest,w,h});
                if(search(unused ^ (1ULL<<i)))return true;
                witness.pop_back();
                std::fill(floor.begin()+xbest,floor.begin()+xbest+w,hbest);
                if(capped)return false;
            }
        }
        return false;
    }
public:
    Solver(int s, std::uint64_t b, std::vector<int> v, bool paired = false): side(s), domino(paired), tiles(std::move(v)), budget(b) {}
    int run() {
        if(side<1 || side>bound || tiles.empty() || tiles.size()>63) return 2;
        std::sort(tiles.begin(),tiles.end(),std::greater<int>());
        long long area=0;
        for(int k:tiles){ if(k<=0 || k>=side)return 2;area+=1LL*k*(domino?2*k:k+1); }
        if(std::adjacent_find(tiles.begin(),tiles.end())!=tiles.end() || area!=1LL*side*side)return 2;
        bool result=search((1ULL<<tiles.size())-1);
        std::cout<<(result?"WITNESS":capped?"UNKNOWN":"EXHAUSTED")<<" "<<nodes<<"\n";
        if(result)for(const auto& t:witness)std::cout<<t.label<<" "<<t.x<<" "<<t.y<<" "<<t.width<<" "<<t.height<<"\n";
        return 0;
    }
};
int main(int argc,char** argv){
    bool paired = argc>1 && std::string(argv[1])=="--domino";
    const int pos = paired ? 2 : 1;
    if(argc<pos+3)return 2;
    std::vector<int> labels;
    for(int i=pos+2;i<argc;++i)labels.push_back(std::atoi(argv[i]));
    return Solver(std::atoi(argv[pos]),std::strtoull(argv[pos+1],nullptr,10),std::move(labels),paired).run();
}
