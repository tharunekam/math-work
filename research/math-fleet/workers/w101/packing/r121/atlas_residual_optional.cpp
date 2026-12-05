#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>

struct Piece { int k,x,y,w,h; };
class OptionalSquare {
    using Mask=std::uint64_t;
    int side,forced;
    std::uint64_t budget,nodes=0;
    std::array<int,64> floor{};
    std::vector<Piece> placed;
    std::set<Mask> seen;
    bool capped=false;

    void visit(Mask remaining,Mask used,int area) {
        if (!area) {
            if (seen.insert(used).second) {
                std::cout<<used;
                for (auto p:placed) std::cout<<" "<<p.k<<" "<<p.x<<" "<<p.y<<" "<<p.w<<" "<<p.h;
                std::cout<<"\n";
            }
            return;
        }
        if (nodes==budget) {capped=true;return;}
        ++nodes;
        int bx=-1,by=-1,bw=side+1,max_short=0;
        for (int x=0;x<side;) {
            int h=floor[x],end=x+1;while(end<side && floor[end]==h) ++end;
            if (h<side && (!x || floor[x-1]>h) && (end==side || floor[end]>h)) {
                if (end-x<bw || (end-x==bw && h>by)) {bx=x;by=h;bw=end-x;}
            }
            if (h<side) {
                int a=x,b=end;while (a && floor[a-1]<=h) --a;
                while(b<side && floor[b]<=h) ++b;
                max_short=std::max(max_short,std::min(side-h,b-a));
            }
            x=end;
        }
        if (bx<0) return;
        while(max_short>0 && max_short*(max_short+1)>area) --max_short;
        remaining&=(1ULL<<max_short)-1;
        if (!remaining) return;
        std::bitset<2081> sums;sums.set(0);
        std::bitset<65> lengths;lengths.set(0);
        for(Mask m=remaining;m;m&=m-1) {
            int k=__builtin_ctzll(m)+1;
            sums|=sums<<(k*(k+1)/2);
            lengths|=(lengths<<k)|(lengths<<(k+1));
        }
        if (!sums[area/2] || !lengths[bw]) return;
        for(int x=0;x<side;) {
            int h=floor[x];if(!lengths[side-h])return;
            do {++x;} while(x<side && floor[x]==h);
        }
        for(Mask m=remaining;m;) {
            const int k=64-__builtin_clzll(m);const Mask bit=1ULL<<(k-1);m^=bit;
            if (placed.empty() && forced && k!=forced) continue;
            for(int rot=0;rot<=1;++rot) {
                const int w=k+rot,h=k+1-rot;
                if(w>bw || by+h>side || !lengths[bw-w] || (placed.empty() && rot))continue;
                if(!placed.empty() && (bx==0 || bx+w==side) && (by==0 || by+h==side) && k>placed.front().k)continue;
                std::fill(floor.begin()+bx,floor.begin()+bx+w,by+h);
                placed.push_back({k,bx,by,w,h});
                visit(remaining^bit,used|bit,area-w*h);
                placed.pop_back();
                std::fill(floor.begin()+bx,floor.begin()+bx+w,by);
                if(capped)return;
            }
        }
    }
public:
    OptionalSquare(int s,int corner,std::uint64_t b):side(s),forced(corner),budget(b){}
    void run() {
        visit((1ULL<<(side-1))-1,0,side*side);
        std::cerr<<(capped?"UNKNOWN":"EXHAUSTED")<<" "<<nodes<<" "<<seen.size()<<"\n";
    }
};
int main(int argc,char**argv) {
    if(argc!=4)return 2;
    int s=std::atoi(argv[1]),c=std::atoi(argv[2]);
    if(s<2 || s>64 || s%2 || c<0 || c>=s)return 2;
    OptionalSquare(s,c,std::strtoull(argv[3],nullptr,10)).run();
}
