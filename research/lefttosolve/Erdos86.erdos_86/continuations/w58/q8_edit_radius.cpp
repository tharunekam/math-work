// Exhaustive bounded-deletion search for a 683-edge square-free Q8.
// Usage: q8_edit_radius INPUT MIN_DELETIONS MAX_DELETIONS [FIRST [LIMIT [neutral]]].
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Graph=std::array<bool,1024>;
using Face=std::array<int,4>;
constexpr int max_deletions=8;
using Key=unsigned __int128;
struct Hash {
    std::size_t operator()(Key value) const {
        const auto lo=static_cast<std::uint64_t>(value);
        const auto hi=static_cast<std::uint64_t>(value>>64);
        return std::hash<std::uint64_t>{}(lo ^ (hi*0x9e3779b97f4a7c15ULL));
    }
};
std::set<Graph> known;
std::vector<Face> faces;
std::array<std::vector<int>,1024> incident;
int edge(int v,int i) { return 128*i+(v%(1<<i))+((v>>(i+1))<<i); }
void geometry() {
    for(int i=0;i<8;++i) for(int j=i+1;j<8;++j) for(int v=0;v<256;++v) {
        if (v&((1<<i)|(1<<j))) continue;
        Face f={edge(v,i),edge(v|(1<<j),i),edge(v,j),edge(v|(1<<i),j)};
        for(int e:f) incident[e].push_back(int(faces.size()));
        faces.push_back(f);
    }
    if(faces.size()!=1792) throw std::runtime_error("invalid face count");
}
void verify(const Graph& g,int size) {
    if(std::count(g.begin(),g.end(),true)!=size) throw std::runtime_error("size");
    for(auto f:faces) if(std::all_of(f.begin(),f.end(),[&](int e){return g[e];}))
        throw std::runtime_error("square");
}
void witness(Graph g,const Graph& original,int ix,int goal) {
    int surplus=int(std::count(g.begin(),g.end(),true))-goal;
    for(int e=0;e<1024 && surplus>0;++e) if(g[e] && !original[e]) {
        g[e]=false;--surplus;
    }
    verify(g,goal);
    std::cout<<goal<<"-edge witness from seed "<<ix<<' ';
    for(int n=255;n>=0;--n) {
        int d=0;for(int b=0;b<4;++b) d+=int(g[4*n+b])<<b;
        std::cout<<"0123456789abcdef"[d];
    }
    std::cout<<std::endl;std::exit(0);
}

struct Missing {
    int edge;
    std::vector<std::array<int,3>> blocks;
};
struct State {
    std::array<int,max_deletions> edges{};
    int length=0;
    Key key() const {
        auto a=edges;std::sort(a.begin(),a.begin()+length);
        Key h=1;
        for(int i=0;i<length;++i) h=(h<<10)|std::uint64_t(a[i]);
        return h;
    }
};
struct Stats {
    std::uint64_t states=0, pruned=0, checked_added_sets=0, known_neutral=0;
    int max_exposed_in_search=0;
};
struct Search {
    const Graph& graph;
    int ix, k, target, anchor;
    std::array<int,max_deletions+1> first_small{};
    Stats& stats;
    std::vector<Missing> missing;
    // For each reference edge, record the missing-edge blocker faces it can break.
    std::array<std::vector<std::pair<int,int>>,1024> affected;
    std::unordered_set<Key,Hash> seen;
    Search(const Graph& g,int i,int limit,int add,Stats& counters):graph(g),ix(i),k(limit),target(add),stats(counters) {
        for(int e=0;e<1024;++e) if(!g[e]) {
            Missing m{e,{}};
            for(int f:incident[e]) {
                std::array<int,3> sides{};int n=0;
                for(int a:faces[f]) if(g[a]) sides[n++]=a;
                if(n==3) m.blocks.push_back(sides);
            }
            if(int(m.blocks.size())<=k) missing.push_back(m);
        }
        std::sort(missing.begin(),missing.end(),[](const auto& a,const auto& b){
            if(a.blocks.size()!=b.blocks.size()) return a.blocks.size()>b.blocks.size();
            return a.edge<b.edge;
        });
        for(int r=0;r<=k;++r) {
            first_small[r]=0;
            while(first_small[r]<int(missing.size()) && int(missing[first_small[r]].blocks.size())>r)
                ++first_small[r];
        }
        for(int m=0;m<int(missing.size());++m)
            for(int j=0;j<int(missing[m].blocks.size());++j)
                for(int e:missing[m].blocks[j]) affected[e].push_back({m,1<<j});
    }

    // With a candidate set of added edges fixed, every remaining full square
    // must lose an original edge. Branch on the first such square.
    void fix_squares(Graph& h,const std::vector<int>& relevant,int pos,int budget) {
        for(int i=pos;i<int(relevant.size());++i) {
            auto f=faces[relevant[i]];
            if(!std::all_of(f.begin(),f.end(),[&](int e){return h[e];})) continue;
            if(budget==0) return;
            for(int e:f) if(graph[e]) {
                h[e]=false;fix_squares(h,relevant,i+1,budget-1);h[e]=true;
            }
            return;
        }
        if (std::count(h.begin(),h.end(),true)>682) witness(h,graph,ix,683);
        if (!known.contains(h)) witness(h,graph,ix,682);
        ++stats.known_neutral;
    }
    void choose_additions(const State& s,const std::vector<int>& opened,std::vector<int>& selected,
                          int next,int needed) {
        if(needed==0) {
            ++stats.checked_added_sets;
            Graph h=graph;
            for(int j=0;j<s.length;++j) h[s.edges[j]]=false;
            std::vector<int> relevant;
            for(int m:selected) {
                int e=missing[m].edge;h[e]=true;
                relevant.insert(relevant.end(),incident[e].begin(),incident[e].end());
            }
            fix_squares(h,relevant,0,k-s.length);
            return;
        }
        for(int j=next;j+needed<=int(opened.size());++j) {
            selected.push_back(opened[j]);
            choose_additions(s,opened,selected,j+1,needed-1);
            selected.pop_back();
        }
    }
    void extend(State s,int m,unsigned unhit) {
        if(!unhit) { visit(s);return; }
        auto bit=unhit&-unhit;
        // The distinct blocking faces of a single missing edge share only
        // that edge. Each needs a distinct original edge deletion.
        for(int e:missing[m].blocks[std::countr_zero(bit)]) {
            s.edges[s.length++]=e;extend(s,m,unhit^bit);--s.length;
        }
    }
    void visit(const State& s) {
        if(!seen.insert(s.key()).second) return;
        ++stats.states;
        int remaining=k-s.length;
        std::array<unsigned char,342> hit{};
        // Only originally missing edges with enough already broken blockers
        // can be opened within the remaining deletion budget.
        std::array<int,7*max_deletions> touched{};
        int nt=0;
        for(int j=0;j<s.length;++j) {
            for(auto [m,b]:affected[s.edges[j]]) {
                if(m<anchor) continue;
                if(!hit[m]) touched[nt++]=m;
                hit[m]|=static_cast<unsigned char>(b);
            }
        }
        auto unhit_for=[&](int m) {
            return ((1u<<missing[m].blocks.size())-1)&~unsigned(hit[m]);
        };
        int split=std::max(anchor,first_small[remaining]);
        int possible=int(missing.size())-split;
        int open_count=int(missing.size())-std::max(anchor,first_small[0]);
        for(int j=0;j<nt;++j) {
            int m=touched[j];unsigned unhit=unhit_for(m);
            open_count+=!unhit;
            possible+=m<split && std::popcount(unhit)<=remaining;
        }
        stats.max_exposed_in_search=std::max(stats.max_exposed_in_search,open_count);
        if(possible<target) {++stats.pruned;return;}
        std::vector<int> opened;
        std::vector<std::pair<int,unsigned>> candidates;
        for(int m=anchor;m<int(missing.size());++m) {
            unsigned unhit=unhit_for(m);
            if(!unhit) opened.push_back(m);
            else if(std::popcount(unhit)<=remaining) candidates.push_back({m,unhit});
        }
        if(int(opened.size())!=open_count || int(opened.size()+candidates.size())!=possible)
            throw std::runtime_error("inconsistent exposure filter");
        if(open_count>=target) {
            std::vector<int> selected{anchor};
            if(opened.front()!=anchor) throw std::runtime_error("anchor is not exposed");
            choose_additions(s,opened,selected,1,target-1);
        }
        for(auto [m,unhit]:candidates) extend(s,m,unhit);
    }
    void run() {
        // The first added edge in this order is the anchor. Edges before it
        // will not be added, but any original edge can still be deleted.
        for(anchor=0;anchor+target<=int(missing.size());++anchor) {
            seen.clear();
            extend(State{},anchor,(1u<<missing[anchor].blocks.size())-1);
        }
    }
};
int main(int argc,char**argv) {
    if(argc<4 || argc>7) return 2;
    int lo=std::stoi(argv[2]),hi=std::stoi(argv[3]);
    int first=argc>=5?std::stoi(argv[4]):0,limit=argc>=6?std::stoi(argv[5]):1000000;
    bool neutral=argc==7 && std::string(argv[6])=="neutral";
    if((argc==7 && !neutral) || (neutral && lo==0)) return 2;
    if(lo<0 || hi<lo || hi>max_deletions || first<0 || limit<1) return 2;
    geometry();
    std::ifstream f(argv[1]);if(!f) return 2;
    std::vector<Graph> seeds;std::string line;
    while(f>>line) {
        if(line.size()!=256) return 2;
        Graph g{};for(int j=0;j<256;++j) {
            int n=std::stoi(line.substr(255-j,1),nullptr,16);
            for(int b=0;b<4;++b) g[4*j+b]=bool(n&(1<<b));
        }
        verify(g,682);seeds.push_back(g);
        if(!known.insert(g).second) return 2;
    }
    if(first>=int(seeds.size())) return 2;
    int stop=std::min(int(seeds.size()),first+limit);
    for(int k=lo;k<=hi;++k) {
        Stats s;
        for(int i=first;i<stop;++i) { Search search(seeds[i],i,k,k+int(!neutral),s);search.run(); }
        std::cout<<"seeds ["<<first<<','<<stop<<") deletions <= "<<k<<", "<<k+int(!neutral)
                 <<(neutral?" additions: no new 682 or 683;":" additions: no 683;")<<" states "<<s.states<<", pruned "<<s.pruned
                 <<", candidate added sets "<<s.checked_added_sets
                 <<", max exposed within anchor suffix "<<s.max_exposed_in_search<<", known neutral terminal paths "<<s.known_neutral<<std::endl;
    }
}
