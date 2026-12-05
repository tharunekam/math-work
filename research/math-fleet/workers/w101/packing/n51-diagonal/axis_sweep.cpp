#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using Mask = std::uint32_t;
using std::vector;

struct Solver {
    int side, n;
    long long limit, visits = 0, complete_axis = 0, coordinate_visits = 0;
    bool reached_limit = false;
    vector<int> width, height, y, x, occupied_to, freed;
    vector<vector<Mask>> by_width;
    vector<vector<int>> starts;
    Mask full;

    void subsets(int next, int sum, Mask chosen) {
        if (chosen) by_width[sum].push_back(chosen);
        for (int i = next; i < n; ++i) {
            int new_sum = sum + width[i];
            if (new_sum <= side) subsets(i+1,new_sum,chosen | (Mask(1)<<i));
        }
    }

    bool place_columns(Mask unused) {
        ++coordinate_visits;
        if (++visits > limit) { reached_limit=true; return false; }
        if (!unused) return *std::min_element(occupied_to.begin(),occupied_to.end())==side;
        auto lowest = std::min_element(occupied_to.begin(),occupied_to.end());
        int col=*lowest, row=lowest-occupied_to.begin();
        if (col==side) return false;
        int run=0;
        while (row+run<side && occupied_to[row+run]==col) ++run;
        for (int i : starts[row]) {
            Mask bit=Mask(1)<<i;
            if (!(unused&bit) || height[i]>run || col+width[i]>side) continue;
            x[i]=col;
            std::fill(occupied_to.begin()+row,occupied_to.begin()+row+height[i],col+width[i]);
            if (place_columns(unused^bit)) return true;
            std::fill(occupied_to.begin()+row,occupied_to.begin()+row+height[i],col);
            if (reached_limit) return false;
        }
        return false;
    }

    bool sweep(int row, Mask unused) {
        if (++visits>limit) { reached_limit=true; return false; }
        if (row==side) {
            if (unused) return false;
            ++complete_axis;
            starts.assign(side,{});
            for(int i=0;i<n;++i) starts[y[i]].push_back(i);
            std::fill(occupied_to.begin(),occupied_to.end(),0);
            return place_columns(full);
        }
        int need=freed[row];
        for (Mask chosen : by_width[need]) {
            if ((chosen&unused)!=chosen) continue;
            bool fits=true;
            for (Mask v=chosen;v;v&=v-1) {
                int i=std::countr_zero(v);
                if(row+height[i]>side) { fits=false; break; }
            }
            if (!fits) continue;
            for (Mask v=chosen;v;v&=v-1) {
                int i=std::countr_zero(v);
                y[i]=row;
                freed[row+height[i]]+=width[i];
            }
            int next=row+1;
            while(next<side && !freed[next]) ++next;
            bool can_continue = next!=side || ((unused^chosen)==0 && freed[side]==side);
            // Every remaining tile must fit vertically somewhere after this event.
            if (can_continue) for(Mask v=unused^chosen;v;v&=v-1) {
                if(next+height[std::countr_zero(v)]>side) { can_continue=false; break; }
            }
            if (can_continue && sweep(next,unused^chosen)) return true;
            for (Mask v=chosen;v;v&=v-1) {
                int i=std::countr_zero(v);
                freed[row+height[i]]-=width[i];
            }
            if (reached_limit) return false;
        }
        return false;
    }

    bool run() {
        full=(Mask(1)<<n)-1;
        by_width.resize(side+1); subsets(0,0,0);
        y.assign(n,0); x.assign(n,0); occupied_to.assign(side,0);
        freed.assign(side+1,0); freed[0]=side;
        return sweep(0,full);
    }
};

int main() {
    int side,n;
    long long limit;
    while(std::cin>>side>>n>>limit) {
        if(side<=0 || n<=0 || n>=31 || limit<=0) return 2;
        Solver s{}; s.side=side; s.n=n; s.limit=limit;
        int area=0;
        for(int i=0;i<n;++i) {
            int w,h;
            if(!(std::cin>>w>>h) || w<=0 || h<=0 || w>side || h>side) return 3;
            s.width.push_back(w); s.height.push_back(h); area+=w*h;
        }
        if(area!=side*side) return 4;
        bool found=s.run();
        std::cout<<(found?"witness":s.reached_limit?"partial":"excluded")<<" "<<s.visits
                 <<" "<<s.complete_axis<<" "<<s.coordinate_visits;
        if(found) for(int i=0;i<n;++i) std::cout<<" "<<s.x[i]<<" "<<s.y[i];
        std::cout<<std::endl;
    }
}
