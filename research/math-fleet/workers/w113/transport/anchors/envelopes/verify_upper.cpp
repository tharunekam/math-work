#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>

using Wide = __int128_t;
using Int = int64_t;
constexpr int N = 13;
const std::array<std::pair<int,int>,28> edges{{
    {0,2},{0,3},{1,3},{1,4},{2,4},{0,5},{0,8},{1,5},{1,8},{2,6},
    {2,9},{3,6},{3,9},{4,7},{4,10},{5,6},{6,7},{7,8},{8,9},{9,10},
    {5,10},{5,11},{7,11},{9,11},{11,12},{6,12},{8,12},{10,12}
}};

void require(bool b,const char* why) {
    if (!b) throw std::runtime_error(why);
}

int verify() {
    int anchors=0;
    Int subsets=0, cutoffs=0, feasible=0;
    Int d;
    while (std::cin >> d) {
        std::array<Int,N> w{}, u{};
        for (Int& v:w) std::cin>>v;
        int full,pivot;
        Int num,den;
        std::cin>>full>>pivot>>num>>den;
        require(std::cin.good() && d>0 && d<100000 && den>0 && den<=5000000 && num>=0
                && 0<=full && full<(1<<N) && 0<=pivot && pivot<=N,"bad input");
        require(pivot==N ? num==0 : (full & (1<<pivot))==0,"pivot also saturated");
        Int total=0,claimed=0,saturated=0;
        int support=0;
        for (int i=0;i<N;i++) {
            require(w[i]>=0 && w[i]<=d,"invalid capacity"); total+=w[i];
            if (w[i]>0) support|=1<<i;
            u[i]=(i==pivot ? num : (full&(1<<i)) ? den*w[i] : 0);
            require(0<=u[i] && u[i]<=den*w[i],"infeasible envelope");
            if (u[i]==den*w[i]) saturated+=u[i];
            claimed+=u[i];
        }
        require(total==d && Wide(210)*claimed>=Wide(109)*d*den,"uniform mass bound");
        require(Wide(2)*saturated>Wide(2)*claimed-Wide(d)*den && claimed<d*den,
                "selected envelope lacks a saturating sharpness cut");
        Wide q=0;
        for (auto [i,j]:edges) q+=Wide(2)*u[i]*u[j];
        require(Wide(25)*q<=Wide(d)*d*den*den,"quadratic witness fails");
        // On each full subset, a mass slice can contain at most one fractional
        // pivot. Disprove every strict increase above the submitted mass.
        for (int sub=support;;sub=(sub-1)&support) {
            ++subsets;
            Int mass=0,q0=0;
            std::array<Int,N> neighbor{};
            for(int i=0;i<N;i++) if(sub&(1<<i)) mass+=w[i];
            for (auto [i,j]:edges) {
                if (sub&(1<<i)) neighbor[j]+=w[i];
                if (sub&(1<<j)) neighbor[i]+=w[j];
                if ((sub&(1<<i)) && (sub&(1<<j))) q0+=2*w[i]*w[j];
            }
            Int budget=d*d-25*q0;
            if (budget>=0) {
                ++feasible;
                Int need=claimed-mass*den;
                require(need>=0,"full subset beats claimed maximum");
                for(int i=0;i<N;i++) {
                    if ((sub&(1<<i)) || w[i]*den<=need) continue;
                    ++cutoffs;
                    require(neighbor[i]>0 && Wide(budget)*den<=Wide(50)*neighbor[i]*need,
                            "a feasible pivot can beat the supplied maximum");
                }
            }
            if (!sub) break;
        }
        ++anchors;
    }
    require(std::cin.eof() && anchors==1776,"missing anchors or invalid trailing data");
    std::cout<<"{\"anchors\":"<<anchors<<",\"subsets\":"<<subsets
             <<",\"feasible_full_subsets\":"<<feasible<<",\"strict_mass_pivot_cutoffs\":"
             <<cutoffs<<",\"saturating_sharpness_cuts\":"<<anchors<<"}\n";
    return 0;
}

int main() {
    try { return verify(); }
    catch (const std::exception& error) { std::cerr << error.what() << "\n"; return 1; }
}
