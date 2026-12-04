// Meet the two exact column transfers at absolute columns 16 and 17.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = std::uint32_t;
using Key = std::uint64_t;
using Cost = std::unordered_map<Key, unsigned>;
constexpr unsigned height = 17, width = 33;
constexpr Mask full = (1u << height) - 1;
struct Tile { Mask x, y, z; };
Key encode(Mask near, Mask far) { return near | (Key(far) << height); }

class LowerTransfer {
    std::array<std::vector<Tile>, height> incident;
    std::map<std::pair<std::vector<Mask>, unsigned>, Cost> cache;
#ifdef WHOLE_GROUP_CROSSCHECK
    std::vector<std::vector<std::pair<Mask, Mask>>> by_first;
#endif

    static void save(Cost& next, Mask near, Mask far, unsigned holes) {
        auto [it, inserted] = next.emplace(encode(near, far), holes);
        if (!inserted && holes < it->second) it->second = holes;
    }

    void fill(Cost& next, Mask u, Mask v, Mask w, unsigned holes, unsigned cap) const {
#ifdef WHOLE_GROUP_CROSSCHECK
        // Independently enumerate the explicit mask of holes in this column.
        const Mask available = full ^ u;
        for (Mask occupied = available; ; occupied = (occupied - 1) & available) {
            unsigned extra = std::popcount(available ^ occupied);
            if (holes + extra <= cap) {
                for (auto [y, z] : by_first[occupied]) {
                    if (!(y & v) && !(z & w)) save(next, v | y, w | z, holes + extra);
                }
            }
            if (!occupied) break;
        }
#else
        if (u == full) { save(next, v, w, holes); return; }
        unsigned pivot = 0, fewest = 100;
        for (Mask todo = full ^ u; todo; todo &= todo - 1) {
            unsigned row = std::countr_zero(todo), count = 0;
            for (auto t : incident[row])
                if (!(u & t.x) && !(v & t.y) && !(w & t.z)) ++count;
            if (count < fewest) {
                pivot = row; fewest = count;
                if (!fewest) break;
            }
        }
        for (auto t : incident[pivot]) {
            if (!(u & t.x) && !(v & t.y) && !(w & t.z))
                fill(next, u | t.x, v | t.y, w | t.z, holes, cap);
        }
        if (holes < cap) fill(next, u | (1u << pivot), v, w, holes + 1, cap);
#endif
    }

public:
    LowerTransfer() {
#ifdef WHOLE_GROUP_CROSSCHECK
        std::vector<std::array<Mask, 3>> groups{{0,0,0}};
#endif
        for (unsigned r=0; r+2<height; ++r) for (unsigned a : {0u,2u}) for (unsigned b : {0u,2u}) {
            std::array<Mask, 3> t{};
            for (unsigned i=0; i<3; ++i) for (unsigned j=0; j<3; ++j)
                if (i==a || j==b) t[j] |= 1u << (r+i);
            for (unsigned i=0; i<height; ++i) if ((t[0] >> i) & 1u)
                incident[i].push_back({t[0],t[1],t[2]});
#ifdef WHOLE_GROUP_CROSSCHECK
            const auto n = groups.size();
            for (std::size_t i=0; i<n; ++i) {
                const auto g = groups[i];
                if (!(g[0]&t[0]) && !(g[1]&t[1]) && !(g[2]&t[2]))
                    groups.push_back({g[0]|t[0],g[1]|t[1],g[2]|t[2]});
            }
#endif
        }
#ifdef WHOLE_GROUP_CROSSCHECK
        std::sort(groups.begin(),groups.end());
        groups.erase(std::unique(groups.begin(),groups.end()),groups.end());
        assert(groups.size()==145927);
        by_first.resize(full+1);
        for (auto g : groups) by_first[g[0]].emplace_back(g[1],g[2]);
#endif
    }

    const Cost& half(const std::vector<Mask>& blocked, unsigned cap) {
        auto key = std::make_pair(blocked,cap);
        auto hit = cache.find(key);
        if (hit != cache.end()) return hit->second;
        Cost states{{encode(blocked[0],blocked[1]), 0}};
        for (std::size_t col=0; col+2<blocked.size() && !states.empty(); ++col) {
            Cost next;
            for (auto [state,holes] : states)
                fill(next, Mask(state & full), Mask(state >> height), blocked[col+2], holes, cap);
            states.swap(next);
        }
        return cache.emplace(std::move(key),std::move(states)).first->second;
    }
    unsigned cache_size() const { return cache.size(); }
};

unsigned min_cost(const Cost& values, unsigned cap) {
    unsigned best = cap+1;
    for (auto [state, cost] : values) best = std::min(best,cost);
    return best;
}
struct Result {
    std::string stage;
    unsigned left, right;
    std::size_t states_left=0, states_right=0, eligible_pairs=0, compatible_pairs=0;
};
Result evaluate(LowerTransfer& solver, const std::array<Mask,width>& fixed, unsigned cap) {
    std::vector<Mask> left(fixed.begin(),fixed.begin()+18);
    std::vector<Mask> right(fixed.rbegin(),fixed.rbegin()+17);
    unsigned la=min_cost(solver.half(left,cap/2),cap/2);
    unsigned rb=min_cost(solver.half(right,cap/2),cap/2);
    if (la+rb>cap) return {"first",la,rb};
    const auto& a=solver.half(left,cap-rb);
    la=min_cost(a,cap-rb);
    if (la+rb>cap) return {"extraA",la,rb};
    const auto& b=solver.half(right,cap-la);
    rb=min_cost(b,cap-la);
    if (la+rb>cap) return {"extraB",la,rb};
    Result out{"join",la,rb,a.size(),b.size()};
#ifdef WHOLE_GROUP_CROSSCHECK
    // Read each half in its own coordinates and physically match the two absolute columns.
    for (auto [w,h] : a) for (auto [q,g] : b) {
        Mask a16=w&full, a17=w>>height, b16=q>>height, b17=q&full;
        int possible=34-std::popcount(fixed[16])-std::popcount(fixed[17])+int(h+g)
            -std::popcount(a16&~fixed[16])-std::popcount(b16&~fixed[16])
            -std::popcount(a17&~fixed[17])-std::popcount(b17&~fixed[17]);
        if (possible>int(cap)) continue;
        ++out.eligible_pairs;
        if ((a16&b16)!=fixed[16] || (a17&b17)!=fixed[17]) continue;
        auto actual=h+g+34-std::popcount(a16|b16)-std::popcount(a17|b17);
        assert(actual==unsigned(possible) && actual<=cap);
        ++out.compatible_pairs;
    }
#else
    const Key hard=encode(fixed[16],fixed[17]);
    const int open=34-std::popcount(hard);
    std::vector<std::pair<int,Key>> ranked;
    for (auto [state,h] : b) {
        Key used=encode(state>>height,state&full) & ~hard;
        ranked.emplace_back(std::popcount(used)-int(h),used);
    }
    std::sort(ranked.rbegin(),ranked.rend());
    for (auto [state,h] : a) {
        Key used=state & ~hard;
        int left_score=std::popcount(used)-int(h);
        for (auto [score, other] : ranked) {
            if (open-left_score-score>int(cap)) break;
            ++out.eligible_pairs;
            if (!(used&other)) ++out.compatible_pairs;
        }
    }
#endif
    return out;
}

unsigned physical_max(const std::vector<Key>& placements, unsigned next, Key used) {
    unsigned best=0;
    for (unsigned i=next; i<placements.size(); ++i)
        if (!(used&placements[i])) best=std::max(best,1+physical_max(placements,i+1,used|placements[i]));
    return best;
}

void controls(LowerTransfer& solver) {
    // Embed small physical rectangles across the seam in the full-sized state space.
    // Backtracking on full cell footprints supplies independent ground truth.
    unsigned checked=0;
    for (unsigned h : {3u,4u,5u}) for (unsigned w : {5u,6u,7u}) for (unsigned mode=0;mode<3;mode++) {
        const unsigned left=16-w/2;
        std::array<Mask,width> fixed; fixed.fill(full);
        Key blocked=0; unsigned free=0;
        for (unsigned r=0;r<h;r++) for (unsigned c=0;c<w;c++) {
            bool omit=mode==1 ? (r==0 && c==0) : mode==2 && (r==h/2 && c==w/2);
            if (omit) blocked|=Key(1)<<(r*w+c);
            else { fixed[c+left]&=~(1u<<(r+3)); ++free; }
        }
        std::vector<Key> legal;
        for (unsigned r=0;r+2<h;r++) for (unsigned c=0;c+2<w;c++)
            for (unsigned a:{0u,2u}) for (unsigned b:{0u,2u}) {
                Key shape=0;
                for (unsigned i=0;i<3;i++) for (unsigned j=0;j<3;j++)
                    if (i==a || j==b) shape|=Key(1)<<((r+i)*w+c+j);
                if (!(shape&blocked)) legal.push_back(shape);
            }
        unsigned optimum=free-5*physical_max(legal,0,0);
        assert(evaluate(solver,fixed,optimum).compatible_pairs>0); ++checked;
        if (optimum) { assert(evaluate(solver,fixed,optimum-1).compatible_pairs==0); ++checked; }
    }
    std::cerr<<"controls "<<checked<<"\n";
}

int main(int argc,char** argv) {
    LowerTransfer solver;
    if (argc==2 && std::string(argv[1])=="--controls") { controls(solver); return 0; }
    const bool eight = argc==2 && std::string(argv[1])=="--eight";
    assert(argc==1 || eight);
    unsigned count; assert(std::cin>>count && (eight ? count>0 : count==299));
    std::size_t pairs=0, joined=0;
    for (unsigned id=0;id<count;id++) {
        std::string line; assert(std::cin>>line && line.size()==width);
        std::array<Mask,width> m;
        for (unsigned c=0;c<width;c++) {assert(line[c]>='0' && line[c]<='3');m[c]=line[c]-'0';}
        Result z=evaluate(solver,m,eight ? 8 : 9);
        std::cout<<id<<" "<<z.stage<<" "<<z.left<<" "<<z.right<<" "<<z.states_left<<" "
                 <<z.states_right<<" "<<z.eligible_pairs<<" "<<z.compatible_pairs<<"\n";
        assert(z.compatible_pairs==0);
        pairs+=z.eligible_pairs; joined+=z.stage=="join";
    }
    std::cerr<<"cached "<<solver.cache_size()<<" joined "<<joined<<" eligible "<<pairs<<"\n";
}
