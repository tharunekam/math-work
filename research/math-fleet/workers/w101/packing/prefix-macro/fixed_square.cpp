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
        for (int row=y; row<side; ++row) {
            if (!events[row]) continue;
            int width=0;
            for (int h:height) {
                if (h<=row) ++width;
                else {
                    if (!lengths[width]) return 0;
                    width=0;
                }
            }
            if (!lengths[width]) return 0;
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
