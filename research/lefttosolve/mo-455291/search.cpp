#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = uint32_t;

struct Position {
    Mask own, enemy;
    unsigned allowance;
    bool black;
};

struct Edge {
    Mask placed, captured;
};

struct Frame {
    Position pos;
    std::vector<Edge> edges;
    size_t next = 0;
    unsigned future = 0;
    bool shortfall = false;
};

struct Board {
    unsigned w, h, n;
    Mask all, left, right;
    uint64_t states = 0, edges = 0, shortfalls = 0;
    int greatestShortfall=0;
    int maxShortSide = -10000;
    unsigned long long bothShortfall = 0;
    unsigned long long everBoth = 0;
    std::vector<std::array<std::vector<Mask>,2>> tables;
    bool foundGap = false, foundShortfall = false;
    std::vector<Frame> stack;
    std::vector<Edge> moves;
    std::unordered_map<uint64_t, int> color;

    Board(unsigned w, unsigned h) : w(w), h(h), n(w*h), all((1u<<n)-1), left(0), right(0) {
        for (unsigned i=0;i<h;i++) left |= 1u<<(i*w);
        right = left<<(w-1);
        for(unsigned t=0;t<(w==h ? 8u : 4u);t++) {
            tables.emplace_back();
            for(unsigned half=0;half<2;half++) {
                auto& tab=tables.back()[half];
                unsigned len = half==0 ? std::min(16u,n) : n-std::min(16u,n);
                tab.resize(1u<<len);
                for(unsigned v=1; v<tab.size(); v++) {
                    unsigned src=16*half+std::countr_zero(v), x=src%w, y=src/w;
                    if(t&4) std::swap(x,y);
                    if(t&1) x=w-1-x;
                    if(t&2) y=h-1-y;
                    tab[v]=tab[v&(v-1)]|(1u<<(x+w*y));
                }
            }
        }
    }
    Mask nbr(Mask s) const {
        return (((s & ~right)<<1) | ((s & ~left)>>1) | (s<<w) | (s>>w)) & all;
    }
    Mask bounded(Mask stones, Mask free) const {
        Mask alive = nbr(free) & stones;
        for (;;) {
            Mask next = alive | (nbr(alive) & stones);
            if (next == alive) return stones ^ alive;
            alive = next;
        }
    }
    Mask transform(Mask s, unsigned g) const {
        return tables[g][0][s & 65535u] | tables[g][1][s >> 16];
    }
    uint64_t key(Position s) const {
        uint64_t least=UINT64_MAX;
        for(unsigned g=0;g<tables.size();g++)
            least=std::min(least,transform(s.own,g) | (uint64_t(transform(s.enemy,g))<<n));
        return least | (uint64_t(s.allowance)<<(2*n));
    }
    Position step(Position s, Edge e) const {
        return {s.enemy^e.captured, s.own|e.placed, 1u+std::popcount(e.captured), !s.black};
    }
    void path(const std::string& name, Position s, int from = -1) const {
        std::cout<<name<<" board="<<w<<"x"<<h<<" moves=";
        for (auto e:moves) std::cout<<e.placed<<",";
        std::cout<<" own="<<s.own<<" enemy="<<s.enemy<<" allowance="<<s.allowance
                 <<" black="<<s.black;
        if(from>=0) std::cout<<" cycle_start="<<from;
        std::cout<<"\n"<<std::flush;
    }
    std::vector<Edge> options(Position s, bool allSizes) {
        Mask empty = all ^ (s.own|s.enemy);
        int count = std::popcount(empty);
        int maxSize = -1;
        uint64_t sizes = 0;
        std::vector<Edge> result;
        if (!allSizes && s.enemy && count<=int(s.allowance)) return result;
        for (Mask m=empty;;m=(m-1)&empty) {
            int k = std::popcount(m);
            if (allSizes || (k>=maxSize && k<=int(s.allowance))) {
                Mask remaining=empty^m;
                Mask cap=bounded(s.enemy,remaining);
                if (!bounded(s.own|m,remaining|cap)) {
                    sizes |= uint64_t(1)<<k;
                    if (k>=maxSize && k<=int(s.allowance)) {
                        if(k>maxSize) result.clear();
                        maxSize=k;
                        if(!cap || cap!=s.enemy) result.push_back({m,cap});
                    }
                }
            }
            if(!m) break;
        }
        if(allSizes && s.enemy && !foundGap && sizes!=((uint64_t(1)<<(count+1))-1)) {
            foundGap=true;
            path("reachable_cardinality_gap",s);
            std::cout<<"  legal_sizes_mask="<<sizes<<" free="<<count<<"\n"<<std::flush;
        }
        if (s.enemy && maxSize < std::min(int(s.allowance),count)) {
            shortfalls++;
            int relative=std::popcount(s.own)+int(s.allowance)-1-std::popcount(s.enemy);
            if(relative>maxShortSide) {
                maxShortSide=relative;
                if(relative>=0) {
                    path("shortfall_of_tied_or_leading_previous_population",s);
                    std::cout<<"  relative="<<relative<<"\n";
                }
            }
            if(!stack.empty() && !moves.empty() && std::popcount(moves.back().placed)<int(stack.back().pos.allowance)) {
                if(!bothShortfall) path("consecutive_shortfalls",s);
                bothShortfall++;
            }
            int deficit=std::min(int(s.allowance),count)-maxSize;
            if(deficit>greatestShortfall) {
                greatestShortfall=deficit;
                if(deficit>1) {path("new_shortfall_record",s);std::cout<<"  deficit="<<deficit<<"\n";}
            }
            if(!foundShortfall) {
                foundShortfall=true;
                path("reachable_allowance_shortfall",s);
                std::cout<<"  max_legal="<<maxSize<<" free="<<count<<"\n"<<std::flush;
            }
        }
        return result;
    }
    bool run(uint64_t limit, bool allSizes, Position start) {
        if(start.own & start.enemy || bounded(start.own,all^(start.own|start.enemy)) ||
           bounded(start.enemy,all^(start.own|start.enemy)) || !start.black ||
           start.allowance!=1 || std::popcount(start.own)!=std::popcount(start.enemy))
            std::abort();
        Mask a=start.own, b=start.enemy;
        while(a) {
            moves.push_back({a&-a,0}); moves.push_back({b&-b,0});
            a &= a-1; b &= b-1;
        }
        int prefix=moves.size();
        stack.push_back({start,options(start, allSizes)});
        color[key(start)] = 1;
        states++;
        while(!stack.empty()) {
            auto& f=stack.back();
            if(f.next==0 && !f.edges.empty()) {
                f.shortfall=std::popcount(f.edges.front().placed)<int(f.pos.allowance);
                if(f.shortfall) f.future|=1;
            }
            if(f.next==f.edges.size()) {
                auto future=f.future;
                if(f.shortfall && (future&2)) {
                    if(!everBoth) path("both_sides_can_shortfall_eventually",f.pos);
                    everBoth++;
                }
                color[key(f.pos)] = -int(1+future);
                stack.pop_back();
                if(!stack.empty()) stack.back().future|=(future>>1)|((future&1)<<1);
                if(!moves.empty()) moves.pop_back();
                continue;
            }
            Edge e=f.edges[f.next++];
            edges++;
            Position t=step(f.pos,e);
            auto seen=color.find(key(t));
            if(seen!=color.end()) {
                if(seen->second>0) {
                    auto frameIndex=seen->second-1;
                    auto d=frameIndex+prefix;
                    bool cap=e.captured!=0;
                    for(size_t j=d;j<moves.size();j++) cap |= moves[j].captured!=0;
                    if(cap) {
                        moves.push_back(e);
                        const Position origin=stack[frameIndex].pos;
                        unsigned g=0;
                        while(g<tables.size() && (transform(origin.own,g)!=t.own ||
                            transform(origin.enemy,g)!=t.enemy)) g++;
                        if(g==tables.size()) std::abort();
                        std::vector<Edge> period(moves.begin()+d,moves.end());
                        while(t.black!=origin.black || t.own!=origin.own || t.enemy!=origin.enemy) {
                            for(auto& u:period) {
                                u={transform(u.placed,g),transform(u.captured,g)};
                                moves.push_back(u); t=step(t,u);
                            }
                        }
                        path("reachable_capture_cycle",t,d);
                        return true;
                    }
                } else {
                    unsigned future=-seen->second-1;
                    f.future|=(future>>1)|((future&1)<<1);
                }
                continue;
            }
            if(states>=limit) {
                std::cout<<"state_limit reached\n"; return false;
            }
            moves.push_back(e);
            color[key(t)] = int(stack.size()+1);
            states++;
            stack.push_back({t,options(t,allSizes)});
        }
        std::cout<<"exhaustive_no_capture_cycle\n";
        return false;
    }
};

int main(int argc, char** argv) {
    if(argc<3 || argc>7 || argc==6) return 2;
    unsigned w=std::stoul(argv[1]), h=std::stoul(argv[2]);
    if(w==0 || h==0 || w*h>28) return 2;
    uint64_t limit=argc>=4?std::stoull(argv[3]):3000000;
    Board b(w,h);
    Position start{0,0,1,true};
    if(argc==7) {start.own=std::stoul(argv[5]); start.enemy=std::stoul(argv[6]);}
    b.run(limit,argc>=5 && std::string(argv[4])=="sizes",start);
    std::cout<<"board="<<w<<"x"<<h<<" states="<<b.states<<" edges="<<b.edges
             <<" shortfall_states="<<b.shortfalls<<" greatest_shortfall="<<b.greatestShortfall
             <<" max_short_side="<<b.maxShortSide<<" observed_consecutive_shortfalls="<<b.bothShortfall
             <<" shortfall_states_with_future_opposite_shortfall="<<b.everBoth<<"\n";
}
