#include <algorithm>
#include <bitset>
#include <cstdint>
#include <iostream>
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
                path.push_back({t.label,x,y,w,h});
                std::fill(height.begin()+x,height.begin()+x+w,y+h);
                int result=run(mask^bit);
                if (result==1) return 1;
                std::fill(height.begin()+x,height.begin()+x+w,y);
                path.pop_back();
                if (result<0) return result;
            }
        }
        return 0;
    }
};

int main() {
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
        int result=s.run((1u<<count)-1);
        std::cout<<id<<" "<<result<<" "<<s.nodes;
        if (result==1) for (Move m:s.path) {
            std::cout<<" "<<m.label<<" "<<m.x<<" "<<m.y<<" "<<m.w<<" "<<m.h;
        }
        std::cout<<"\n";
    }
}
