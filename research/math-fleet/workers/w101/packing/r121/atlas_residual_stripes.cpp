#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <unordered_map>

struct Tile { int k, x, y, w, h; };

class Packing {
    static constexpr int limit = 256;
    using Lengths = std::bitset<limit+1>;
    using Mask = std::uint64_t;
    int side, forced_corner;
    std::uint64_t budget, nodes = 0;
    std::vector<int> labels;
    std::array<bool,limit+1> paired{};
    int long_side(int k) const { return paired[k] ? 2*k : k+1; }
    std::vector<std::array<Lengths,2>> positions;
    std::array<int,limit> floor{};
    std::vector<Tile> placed;
    bool capped = false;
    // For R_k, the alternating-column and alternating-row sums, divided
    // by two, are (±ceil(k/2),0) or (0,±ceil(k/2)). Each target X+Y,
    // X-Y consequently belongs to the signed sums of the remaining weights.
    // A k by 2k fused pair has weight k if k is odd, otherwise zero.
    static constexpr int color_bound=2048;
    using ColorSet=std::bitset<color_bound+1>;
    struct Shades { ColorSet subset; int total=0; };
    std::unordered_map<Mask,Shades> color_cache;
    int weight(int k) const { return paired[k] ? (k%2)*k : (k+1)/2; }
    bool colors_possible(Mask unused,int x,int y) {
        if (__builtin_popcountll(unused)>15) return true;
        auto it=color_cache.find(unused);
        if (it==color_cache.end()) {
            Shades z;z.subset.set(0);
            for(auto m=unused;m;m&=m-1) {
                int v=weight(labels[__builtin_ctzll(m)]);
                z.total+=v;z.subset|=z.subset<<v;
            }
            // sum(weight) <= sum(k) <= sqrt(63*side^2) < 2048.
            if(color_cache.size()>=32000) color_cache.clear();
            it=color_cache.emplace(unused,z).first;
        }
        const auto& z=it->second;
        auto has=[&](int t) {
            int r=z.total+t;
            return r>=0 && r<=2*z.total && r%2==0 && z.subset[r/2];
        };
        return has(x+y) && has(x-y);
    }

    void normal_positions() {
        positions.resize(labels.size());
        for (std::size_t i=0;i<labels.size();++i) {
            // Other tiles crossing one row are disjoint subsets to the left
            // and right. These two sums give necessary normal coordinates.
            std::array<Lengths,limit+1> dp{};
            dp[0].set(0);
            for (std::size_t j=0;j<labels.size();++j) if (i!=j) {
                int k=labels[j],longer=long_side(k);
                for (int l=side;l>=0;--l) {
                    auto prior=dp[l];
                    if (prior.none()) continue;
                    if (l+k<=side) dp[l+k]|=prior;
                    if (l+longer<=side) dp[l+longer]|=prior;
                    dp[l]|=(prior<<k)|(prior<<longer);
                }
            }
            for (int rot=0;rot<2;++rot) {
                int w=rot ? long_side(labels[i]) : labels[i];
                for (int l=0;l+w<=side;++l) if (dp[l][side-l-w]) positions[i][rot].set(l);
            }
        }
    }
    static void add_range(std::array<int,limit+2>& delta,int lo,int hi,int amount) {
        if (lo<=hi) { delta[lo]+=amount; delta[hi+1]-=amount; }
    }
    bool search(Mask unused,int area,int color_x,int color_y) {
        if (!unused) return std::all_of(floor.begin(),floor.begin()+side,[this](int h){return h==side;});
        if (nodes>=budget) { capped=true; return false; }
        ++nodes;
        if (!colors_possible(unused,color_x,color_y)) return false;
        Lengths attainable(1),levels;
        std::array<int,limit+2> capacity_delta{};
        std::array<int,limit+1> remaining_area{};
        for (auto m=unused;m;m&=m-1) {
            int k=labels[__builtin_ctzll(m)];
            attainable|=(attainable<<k)|(attainable<<long_side(k));
            remaining_area[k]=k*long_side(k);
        }
        int bx=-1,bw=side+1,by=-1;
        for (int x=0;x<side;) {
            int h=floor[x],end=x+1;
            while(end<side && floor[end]==h) ++end;
            if (!attainable[side-h]) return false;
            levels.set(h);
            if (h<side && (x==0 || floor[x-1]>h) && (end==side || floor[end]>h)) {
                int w=end-x;
                if (!attainable[w]) return false;
                if (w<bw || (w==bw && h>by)) { bx=x;bw=w;by=h; }
            }
            x=end;
        }
        // Let F_k(y) be the total length of the horizontal free components
        // of length >=k at height y. The area coverable by k-by-k squares is
        // sum_{y=0}^{side-k-1} F_k(y) + k*F_k(side-k). Each remaining tile
        // whose short edge is >=k must be contained in this area.
        levels.set(side);
        for (int y=0;y<side;++y) if (levels[y]) {
            int next=y+1;while (!levels[next]) ++next;
            for (int x=0;x<side;) {
                while(x<side && floor[x]>y) ++x;
                int from=x;while(x<side && floor[x]<=y) ++x;
                int w=x-from;
                if (!w) continue;
                if (!attainable[w]) return false;
                add_range(capacity_delta,1,std::min(w,side-next),w*(next-y));
                add_range(capacity_delta,side-next+1,std::min(w,side-y),w*(side-y));
            }
        }
        int capacity=0,required=area;
        for (int k=1;k<=labels.front();++k) {
            capacity+=capacity_delta[k];
            if (remaining_area[k]) {
                if (required>capacity) return false;
                required-=remaining_area[k];
            }
        }
        if (bx<0) return false;
        for (auto m=unused;m;m&=m-1) {
            int i=__builtin_ctzll(m),k=labels[i];
            for (int rot=0;rot<2;++rot) {
                int w=rot ? long_side(k) : k, h=rot ? k : long_side(k);
                if (w>bw || by+h>side || !positions[i][rot][bx] || !positions[i][1-rot][by]
                    || !attainable[bw-w]) continue;
                if (placed.empty() && (rot || (forced_corner && k!=forced_corner))) continue;
                // Move the largest of the four corner tiles to the initial
                // corner, then transpose to fix its orientation.
                if (!placed.empty() && (bx==0 || bx+w==side) && (by==0 || by+h==side)
                    && k>placed.front().k) continue;
                std::fill(floor.begin()+bx,floor.begin()+bx+w,by+h);
                placed.push_back({k,bx,by,w,h});
                int dx=w%2 ? (bx%2 ? -h/2 : h/2) : 0;
                int dy=h%2 ? (by%2 ? -w/2 : w/2) : 0;
                if (search(unused^(1ULL<<i),area-k*long_side(k),color_x-dx,color_y-dy)) return true;
                placed.pop_back();
                std::fill(floor.begin()+bx,floor.begin()+bx+w,by);
                if (capped) return false;
            }
        }
        return false;
    }
public:
    Packing(int s,std::uint64_t b,std::vector<int> ks,int corner):side(s),forced_corner(corner),budget(b),labels(std::move(ks)) {}
    int run() {
        if (side<1 || side>limit || labels.empty() || labels.size()>63) return 2;
        std::array<bool,limit+1> used{};
        for (int& id:labels) {
            if (id==0 || std::abs(id)>=side) return 2;
            const int k=std::abs(id);
            if (used[k] || (id<0 && (k<2 || used[k-1]))) return 2;
            used[k]=true;
            if (id<0) { used[k-1]=true; paired[k]=true; id=k; }
        }
        std::sort(labels.begin(),labels.end(),std::greater<int>());
        int total=0;
        for (int k:labels) {
            if (k<=0 || k>=side) return 2;
            total+=k*long_side(k);
        }
        if (total!=side*side || std::adjacent_find(labels.begin(),labels.end())!=labels.end()) return 2;
        if (forced_corner && std::find(labels.begin(),labels.end(),forced_corner)==labels.end()) return 2;
        normal_positions();
        bool found=search((1ULL<<labels.size())-1,total,0,0);
        std::cout<<(found?"WITNESS":capped?"UNKNOWN":forced_corner?"EXHAUSTED_CORNER":"EXHAUSTED")<<" "<<nodes<<"\n";
        if (found) for (auto t:placed) {
            auto put=[](int k,int x,int y,int w,int h) {
                std::cout<<k<<" "<<x<<" "<<y<<" "<<w<<" "<<h<<"\n";
            };
            if (!paired[t.k]) put(t.k,t.x,t.y,t.w,t.h);
            else if (t.w==t.k) {
                put(t.k-1,t.x,t.y,t.k,t.k-1);
                put(t.k,t.x,t.y+t.k-1,t.k,t.k+1);
            } else {
                put(t.k-1,t.x,t.y,t.k-1,t.k);
                put(t.k,t.x+t.k-1,t.y,t.k+1,t.k);
            }
        }
        return 0;
    }
};

int main(int argc,char** argv) {
    if (argc<4) return 2;
    std::vector<int> labels;
    int start=3,corner=0;
    if (std::string(argv[3])=="--corner") {
        if(argc<6)return 2;
        corner=std::atoi(argv[4]);start=5;
        if(corner<1)return 2;
    }
    for (int i=start;i<argc;++i) labels.push_back(std::atoi(argv[i]));
    return Packing(std::atoi(argv[1]),std::strtoull(argv[2],nullptr,10),std::move(labels),corner).run();
}
