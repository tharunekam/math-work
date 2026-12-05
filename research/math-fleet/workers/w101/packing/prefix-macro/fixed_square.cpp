#include <algorithm>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>
using std::vector;
constexpr int MaxSide = 256;

struct Tile {int w, h, label;};
struct Move {int label, x, y, w, h;};

struct Search {
    int side;
    long long budget, nodes = 0;
    vector<Tile> tiles;
    vector<int> height;
    vector<Move> path;

    // An even square tiled by mixed-parity rectangles has four signed sums
    // equal to zero. A tile contributes half its even side to just one sum.
    // For an odd width, that sum is indexed by the parity of its starting row
    // and signed by its starting column. Transpose this rule for an odd height.
    bool use_parity = false;
    int balances[4] = {};
    int even_weight[31] = {};

    void update_balance(int x, int y, int w, int h, int direction) {
        if (!use_parity) return;
        const bool odd_width = w % 2 != 0;
        const int bucket = odd_width ? y % 2 : 2 + x % 2;
        const int alternating_origin = odd_width ? x : y;
        const int weight = (odd_width ? h : w) / 2;
        balances[bucket] += direction * (alternating_origin % 2 ? -weight : weight);
    }

    bool parity_possible(unsigned mask) const {
        if (!use_parity) return true;
        int total = 0;
        for (unsigned left = mask; left; left &= left-1)
            total += even_weight[__builtin_ctz(left)];
        int demand = 0;
        for (int v : balances) demand += std::abs(v);
        if (demand > total || (total-demand) % 2) return false;
        // Each sign projection of these four sums must itself split the
        // remaining half-lengths into a plus and a minus subset.
        if (__builtin_popcount(mask) > 15) return true;
        constexpr int max_words = (15 * MaxSide / 2) / 64 + 1;
        uint64_t sums[max_words] = {1};
        int used = 0;
        for (unsigned left = mask; left; left &= left-1) {
            const int value = even_weight[__builtin_ctz(left)];
            const int words = value / 64, bits = value % 64;
            for (int j = (used+value)/64; j >= words; --j) {
                uint64_t add = sums[j-words] << bits;
                if (bits && j > words) add |= sums[j-words-1] >> (64-bits);
                sums[j] |= add;
            }
            used += value;
        }
        for (int pattern = 0; pattern < 8; ++pattern) {
            int signed_sum = balances[3];
            for (int i=0; i<3; ++i)
                signed_sum += ((pattern >> i) & 1) ? balances[i] : -balances[i];
            const int wanted = (total+signed_sum)/2;
            if (!(sums[wanted/64] & (uint64_t(1) << (wanted%64)))) return false;
        }
        return true;
    }

    int central = -1, margin = 0;

    bool central_possible(int x, int y, int w, int h, unsigned remaining) const {
        if (x < margin || y < margin || side-x-w < margin || side-y-h < margin) return false;
        for (int direction=0; direction<2; ++direction) {
            unsigned choices[4] = {};
            for (unsigned i=0; i<tiles.size(); ++i) {
                if (int(i)==central) continue;
                for (int flip=0; flip<2; ++flip) {
                    int a = flip ? tiles[i].h : tiles[i].w;
                    int b = flip ? tiles[i].w : tiles[i].h;
                    // A larger neighbor covers a whole central side and extends
                    // strictly past precisely one endpoint. The extensions cycle.
                    int dx[4] = {direction ? x+w-a : x, x+w,
                                 direction ? x : x+w-a, x-a};
                    int dy[4] = {y-b, direction ? y+h-b : y,
                                 y+h, direction ? y : y+h-b};
                    for (int face=0; face<4; ++face) {
                        int cx=dx[face], cy=dy[face];
                        if (cx<0 || cy<0 || cx+a>side || cy+b>side) continue;
                        bool valid=false;
                        if (remaining & (1u<<i)) {
                            valid=std::all_of(height.begin()+cx,height.begin()+cx+a,
                                              [cy](int v){return v<=cy;});
                        } else {
                            for (Move m:path) {
                                if (m.label==tiles[i].label && m.x==cx && m.y==cy &&
                                    m.w==a && m.h==b) { valid=true; break; }
                            }
                        }
                        if (valid) choices[face] |= 1u<<i;
                    }
                }
            }
            // Hall's condition for four different neighbors.
            bool possible=true;
            for (unsigned f=1; f<16 && possible; ++f) {
                unsigned labels=0;
                for (int j=0;j<4;++j) if(f&(1u<<j)) labels |= choices[j];
                if (__builtin_popcount(labels)<__builtin_popcount(f)) possible=false;
            }
            if (possible) return true;
        }
        return false;
    }

    // 1 = witness, 0 = exhausted, -1 = budget reached.
    int run(unsigned mask) {
        if (++nodes > budget) return -1;
        if (!mask) return *std::min_element(height.begin(),height.end()) == side;
        std::bitset<MaxSide+1> lengths;
        lengths.set(0);
        for (unsigned i=0; i<tiles.size(); ++i) {
            if (!(mask & (1u<<i))) continue;
            lengths |= (lengths << tiles[i].w) | (lengths << tiles[i].h);
        }
        std::bitset<MaxSide+1> events;
        for (int h: height) {
            if (!lengths[side-h]) return 0;
            if (h<side) events.set(h);
        }
        // The uncovered intervals on each event row have to be tiled by
        // distinct remaining rectangles crossing that row.
        int y = *std::min_element(height.begin(),height.end());
        int max_width[MaxSide+1] = {};
        int width_demand[MaxSide+1] = {};
        int height_demand[MaxSide+1] = {};
        int supply[MaxSide+1] = {};
        for (int h : height) height_demand[side-h] += side-h;
        int previous_width = 0;
        for (int row=y; row<side; ++row) {
            if (!events[row]) {
                max_width[row] = previous_width;
                continue;
            }
            int top = row+1;
            while (top<side && !events[top]) ++top;
            int width = 0;
            int widest = 0;
            for (int x=0; x<=side; ++x) {
                if (x<side && height[x]<=row) {
                    ++width;
                } else if (width) {
                    if (!lengths[width]) return 0;
                    width_demand[width] += width*(top-row);
                    widest = std::max(widest,width);
                    width = 0;
                }
            }
            previous_width = max_width[row] = widest;
        }
        for (unsigned i=0; i<tiles.size(); ++i) {
            if (!(mask & (1u<<i))) continue;
            int a=tiles[i].w, b=tiles[i].h;
            // Sliding a tile to the top preserves feasibility in a skyline.
            bool fits = b<=side && max_width[side-b]>=a;
            fits |= a<=side && max_width[side-a]>=b;
            if (!fits) return 0;
            supply[std::min(a,b)] += a*b;
        }
        // Every cell in a narrow horizontal (respectively vertical) interval
        // has to be covered by a tile whose shorter side fits that interval.
        int area_available=0, horizontal=0, vertical=0;
        for (int span=1; span<=side; ++span) {
            area_available += supply[span];
            horizontal += width_demand[span];
            vertical += height_demand[span];
            if (std::max(horizontal,vertical)>area_available) return 0;
        }
        if (central>=0 && (mask & (1u<<central))) {
            // Every central side has a larger neighbor between it and the board edge.
            bool interior_fits=false;
            Tile t=tiles[central];
            for (int flip=0;flip<2 && !interior_fits;++flip) {
                int w=flip?t.h:t.w,h=flip?t.w:t.h,span=0;
                if (2*margin+h>side) continue;
                for (int col=margin; col<side-margin; ++col) {
                    if (height[col] <= side-margin-h) ++span; else span=0;
                    if (span>=w) { interior_fits=true; break; }
                }
            }
            if (!interior_fits) return 0;
        }
        if (!parity_possible(mask)) return 0;
        int x = std::find(height.begin(),height.end(),y)-height.begin();
        int end=x;
        while (end<side && height[end]==y) ++end;
        for (unsigned i=0; i<tiles.size(); ++i) {
            unsigned bit=1u<<i;
            if (!(mask&bit)) continue;
            const Tile t=tiles[i];
            for (int flipped=0; flipped<2; ++flipped) {
                int w=flipped?t.h:t.w, h=flipped?t.w:t.h;
                if (flipped && w==h) continue;
                if (x+w>end || y+h>side) continue;
                if (path.empty() && w>h) continue; // transpose the whole board
                if (int(i)==central && !central_possible(x,y,w,h,mask^bit)) continue;
                update_balance(x,y,w,h,1);
                path.push_back({t.label,x,y,w,h});
                std::fill(height.begin()+x,height.begin()+x+w,y+h);
                int result=run(mask^bit);
                if (result==1) return 1;
                std::fill(height.begin()+x,height.begin()+x+w,y);
                path.pop_back();
                update_balance(x,y,w,h,-1);
                if (result<0) return result;
            }
        }
        return 0;
    }
};

int main(int argc, char** argv) {
    const bool parity = argc == 2 && std::string_view(argv[1]) == "--parity";
    if (argc != (parity ? 2 : 1)) return 2;
    int id, side, count;
    long long budget;
    while (std::cin>>id>>side>>budget>>count) {
        if (side<=0 || side>MaxSide || count>=31 || count<1) return 2;
        Search s{side,budget};
        s.height.assign(side,0);
        int area=0;
        for (int i=0;i<count;++i) {
            Tile t;
            if (!(std::cin>>t.w>>t.h>>t.label) || t.w<1 || t.h<1) return 3;
            s.tiles.push_back(t);
            area+=t.w*t.h;
        }
        if (area!=side*side) return 4;
        std::sort(s.tiles.begin(),s.tiles.end(),[](Tile a,Tile b){
            return a.w*a.h>b.w*b.h;
        });
        s.use_parity = parity && side % 2 == 0;
        for (int i = 0; i < count; ++i) {
            const Tile t = s.tiles[i];
            if (t.w > side || t.h > side || (t.w % 2 == t.h % 2)) s.use_parity = false;
            s.even_weight[i] = (t.w % 2 ? t.h : t.w) / 2;
        }
        if (count>=5) {
            int c=count-1;
            int smallest_other=side+1;
            for (int i=0;i<count-1;++i) {
                smallest_other=std::min(smallest_other,std::min(s.tiles[i].w,s.tiles[i].h));
            }
            if (std::max(s.tiles[c].w,s.tiles[c].h)<smallest_other) {
                s.central=c;
                s.margin=smallest_other;
            }
        }
        int result=s.run((1u<<count)-1);
        std::cout<<id<<" "<<result<<" "<<s.nodes;
        if (result==1) for (Move m:s.path) {
            std::cout<<" "<<m.label<<" "<<m.x<<" "<<m.y<<" "<<m.w<<" "<<m.h;
        }
        std::cout<<"\n";
    }
}
