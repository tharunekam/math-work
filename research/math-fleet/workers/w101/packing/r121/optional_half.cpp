// Enumerate ordinary k by (k+1) oblong inventories on a width by 2*width rectangle.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>

struct Piece { int k,x,y,w,h; };
class OptionalHalf {
    using Mask=std::uint64_t;
    int width,height,forced;
    std::uint64_t budget,nodes=0;
    std::array<int,64> floor{};
    std::vector<Piece> placed;
    std::set<Mask> seen;
    bool capped=false;

    static Mask lower_bits(int n) { return n==64?~Mask{0}:(Mask{1}<<n)-1; }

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
        int bx=-1,by=-1,bw=width+1,max_short=0;
        for (int x=0;x<width;) {
            int h=floor[x],end=x+1;while(end<width && floor[end]==h) ++end;
            if (h<height && (!x || floor[x-1]>h) && (end==width || floor[end]>h)) {
                if (end-x<bw || (end-x==bw && h>by)) {bx=x;by=h;bw=end-x;}
            }
            if (h<height) {
                int a=x,b=end;while (a && floor[a-1]<=h) --a;
                while(b<width && floor[b]<=h) ++b;
                max_short=std::max(max_short,std::min(height-h,b-a));
            }
            x=end;
        }
        if (bx<0) return;
        while(max_short>0 && max_short*(max_short+1)>area) --max_short;
        remaining&=lower_bits(max_short);
        if (!remaining) return;
        std::bitset<4097> sums;sums.set(0);
        std::bitset<129> lengths;lengths.set(0);
        for(Mask m=remaining;m;m&=m-1) {
            int k=__builtin_ctzll(m)+1;
            sums|=sums<<(k*(k+1)/2);
            lengths|=(lengths<<k)|(lengths<<(k+1));
        }
        if (!sums[area/2] || !lengths[bw]) return;
        for(int x=0;x<width;) {
            int h=floor[x];if(!lengths[height-h])return;
            do {++x;} while(x<width && floor[x]==h);
        }
        for(Mask m=remaining;m;) {
            const int k=64-__builtin_clzll(m);const Mask bit=1ULL<<(k-1);m^=bit;
            if (placed.empty() && forced && k!=forced) continue;
            for(int rot=0;rot<=1;++rot) {
                const int w=k+rot,h=k+1-rot;
                if(w>bw || by+h>height || !lengths[bw-w])continue;
                if(!placed.empty() && (bx==0 || bx+w==width) && (by==0 || by+h==height) && k>placed.front().k)continue;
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
    OptionalHalf(int s,int corner,std::uint64_t b):width(s),height(2*s),forced(corner),budget(b){}
    void run() {
        visit(lower_bits(width),0,width*height);
        std::cerr<<(capped?"UNKNOWN":"EXHAUSTED")<<" "<<nodes<<" "<<seen.size()<<"\n";
    }
};
int main(int argc,char**argv) {
    if(argc!=4)return 2;
    int s=std::atoi(argv[1]),c=std::atoi(argv[2]);
    if(s<1 || s>64 || c<0 || c>s)return 2;
    OptionalHalf(s,c,std::strtoull(argv[3],nullptr,10)).run();
}
