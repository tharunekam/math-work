// Exhaustive Q3 matching checks and Q4 monotone exchange census.
// Compile with c++ -std=c++17 -O2 corner_exchange.cpp -o corner_exchange.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Mask = uint32_t;
using std::vector;
static int size(Mask g) { return __builtin_popcount(g); }
static Mask bit(int i) { return Mask(1) << i; }
static int first(Mask g) { return __builtin_ctz(g); }
static void require(bool condition) {
    if (!condition) throw std::runtime_error("census invariant failed");
}
static vector<Mask> subsets(Mask mask) {
    vector<Mask> result;
    for (Mask s = mask;; s = (s - 1) & mask) {
        result.push_back(s);
        if (!s) return result;
    }
}

struct Cube {
    int n;
    int id[16][4]{};
    vector<std::pair<int,int>> edges;
    vector<Mask> faces, axes, corners;
    explicit Cube(int d): n(d), axes(d) {
        for (int i = 0; i < n; ++i) for (int v = 0; v < (1<<n); ++v) {
            if (v & (1<<i)) continue;
            int k = int(edges.size());
            edges.push_back({v,i});
            id[v][i] = id[v^(1<<i)][i] = k;
            axes[i] |= bit(k);
        }
        for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
            for (int v=0; v<(1<<n); ++v) if (!(v & ((1<<i)|(1<<j))))
                faces.push_back(face(v,i,j));
            for (int a=0; a<2; ++a) for (int b=0; b<2; ++b) {
                Mask m=0;
                for (int k=0; k<int(edges.size()); ++k) {
                    auto [v,t]=edges[k];
                    if ((t==i && ((v>>j)&1)==a) || (t==j && ((v>>i)&1)==b))
                        m |= bit(k);
                }
                corners.push_back(m);
            }
        }
    }
    Mask face(int v,int i,int j) const {
        return bit(id[v][i]) | bit(id[v^(1<<j)][i]) | bit(id[v][j]) | bit(id[v^(1<<i)][j]);
    }
    bool legal(Mask g,bool covered) const {
        for (Mask f:faces) if ((g&f)==f || (covered && !(g&f))) return false;
        return true;
    }
};

// Independent of free-mask enumeration: orient the bipartite L/Z clauses,
// take transitive closure, and compute its matching number by Hall deficiency.
static int matching_optimum(const Cube& cube,Mask fixed,Mask free,bool covered) {
    vector<int> ids;
    for (Mask s=free; s; s&=s-1) ids.push_back(first(s));
    int p=int(ids.size());
    vector<int> neighbor(p), retained(p), absent(p), color(p,-1);
    for (Mask f:cube.faces) {
        Mask pair=f&free;
        if (!pair) {
            if ((f&fixed)==f || (covered && !(f&fixed))) return -1;
            continue;
        }
        require(size(pair)==2);
        int a=std::find(ids.begin(),ids.end(),first(pair))-ids.begin();
        int b=std::find(ids.begin(),ids.end(),first(pair&(pair-1)))-ids.begin();
        neighbor[a]|=1<<b; neighbor[b]|=1<<a;
        if ((f&fixed)==(f&~free)) { retained[a]|=1<<b; retained[b]|=1<<a; }
        if (covered && !(f&fixed)) { absent[a]|=1<<b; absent[b]|=1<<a; }
    }
    for (int root=0; root<p; ++root) if (color[root]<0) {
        vector<int> q{root}; color[root]=0;
        for (size_t h=0;h<q.size();++h) {
            int a=q[h];
            for (int b=0;b<p;++b) if (neighbor[a]&(1<<b)) {
                if (color[b]<0) { color[b]=1-color[a];q.push_back(b); }
                require(color[b]!=color[a]);
            }
        }
    }
    vector<int> reach(p);
    for (int i=0;i<p;++i) reach[i]=color[i]?absent[i]:retained[i];
    for (int k=0;k<p;++k) for (int i=0;i<p;++i)
        if (reach[i]&(1<<k)) reach[i]|=reach[k];
    // Hall deficiency gives p - matching number, including both color classes.
    int left=0, side=0, deficiency=0;
    for (int i=0;i<p;++i) if (!color[i]) { left++;side|=1<<i; }
    for (Mask a:subsets(side)) {
        int neighbors=0;
        for (int i=0;i<p;++i) if (a&(1<<i)) neighbors|=reach[i];
        deficiency=std::max(deficiency,size(a)-size(neighbors&~side));
    }
    return p-left+deficiency;
}
static void q3_test() {
    Cube cube(3);
    vector<Mask> moves=cube.axes;
    moves.insert(moves.end(),cube.corners.begin(),cube.corners.end());
    int count[2]{},feasible[2]{};
    for (Mask m:moves) for (Mask fixed:subsets((bit(12)-1)^m)) for (int c:{0,1}) {
        int optimum=-1;
        for (Mask s:subsets(m)) if (cube.legal(fixed|s,c)) optimum=std::max(optimum,size(s));
        require(optimum==matching_optimum(cube,fixed,m,c));
        count[c]++;feasible[c]+=optimum>=0;
    }
    std::cout<<"Q3 matching vs subsets, checks "<<count[0]<<"/"<<count[1]
             <<", feasible "<<feasible[0]<<"/"<<feasible[1]<<" (square-free/covered)\n";
}

// A maximum misses one edge per face, so its eight omitted edges are a perfect matching.
static vector<Mask> maxima(const Cube& cube) {
    vector<Mask> result;
    auto visit=[&](auto&& self,int vertices,Mask omitted)->void {
        if (!vertices) {
            if (cube.legal(~omitted,true)) result.push_back(~omitted);
            return;
        }
        int u=first(vertices);
        for (int i=0;i<4;++i) {
            int v=u^(1<<i);
            if (vertices&(1<<v)) self(self,vertices^(1<<u)^(1<<v),omitted|bit(cube.id[u][i]));
        }
    };
    visit(visit,(1<<16)-1,0);require(result.size()==8);
    return result;
}
static vector<Mask> starts(const Cube& c) {
    vector<Mask> blocks;
    for (int i=0;i<4;i++) blocks.push_back(c.face(i,2,3));
    for (int i:{4,8,12}) blocks.push_back(c.face(i,0,1));
    vector<Mask> result;
    auto go=[&](auto&& self,int d,Mask g)->void {
        if (d==7) { if (c.legal(g,false)) result.push_back(g);return; }
        for (Mask f=blocks[d]; f; f&=f-1) self(self,d+1,g|(blocks[d]^bit(first(f))));
    };
    go(go,0,0);require(result.size()==456);return result;
}

using Table=std::array<std::array<Mask,256>,4>;
static vector<Table> symmetries(const Cube& c) {
    vector<Table> result;
    std::array<int,4> perm{0,1,2,3};
    do {
        for (int translation=0;translation<16;++translation) {
            Table t{};
            vector<Mask> monomials;
            for (auto [v,i]:c.edges) {
                int w=translation;
                for (int j=0;j<4;++j) if (v&(1<<j)) w^=1<<perm[j];
                monomials.push_back(bit(c.id[w][perm[i]]));
            }
            for (int b=0;b<4;b++) for (int x=1;x<256;x++)
                t[b][x]=t[b][x&(x-1)]|monomials[8*b+first(x)];
            result.push_back(t);
        }
    } while (std::next_permutation(perm.begin(),perm.end()));
    return result;
}
struct Move { Mask m; vector<Mask> options; };
using Dist=std::unordered_map<Mask,int>;
struct Search {
    const Cube& cube;
    const vector<Table>& sym;
    vector<Move> moves;
    explicit Search(const Cube& c,const vector<Table>& s,const vector<Mask>& masks):cube(c),sym(s) {
        for (Mask m:masks) moves.push_back({m,subsets(m)});
    }
    template<class F> void neighbors(Mask g,int low,int high,bool covered,F f) const {
        for (const auto& move:moves) {
            Mask fixed=g&~move.m;
            int k=size(fixed);
            for (Mask s:move.options) {
                int n=k+size(s);
                if (n<low || n>high) continue;
                Mask h=fixed|s;
                if (h!=g && cube.legal(h,covered)) f(h);
            }
        }
    }
    Dist reverse(const vector<Mask>& terminal,bool covered) const {
        Dist dist;
        std::queue<Mask> q;
        auto insert_orbit=[&](Mask g,int d) {
            if (dist.count(g))return;
            for (const Table& t:sym)
                dist.emplace(t[0][g&255]|t[1][(g>>8)&255]|t[2][(g>>16)&255]|t[3][g>>24],d);
            q.push(g);
        };
        for (Mask g:terminal) insert_orbit(g,0);
        while(!q.empty()) {
            Mask g=q.front();q.pop();
            int d=dist.at(g);
            neighbors(g,21,size(g),covered,[&](Mask h){insert_orbit(h,d+1);});
        }
        return dist;
    }
    std::pair<int,Mask> step(Mask g,const Dist& dist,bool covered) const {
        int best=-1;Mask winner=0;
        neighbors(g,size(g),24,covered,[&](Mask h){
            auto it=dist.find(h);
            if (it!=dist.end() && (best<0||it->second+1<best ||
                (it->second+1==best && h<winner))) { best=it->second+1;winner=h; }
        });
        return {best,winner};
    }
};
static void histogram(const std::map<int,int>& h) {
    for (auto [k,v]:h) std::cout<<' '<<k<<'='<<v;
    std::cout<<'\n';
}
// Independent total counts: cut Q4 into ordered Q3 facets and enumerate
// all crossing choices with two 256-bit independence tables.
static std::array<std::map<int,int>,2> totals() {
    using Bits = std::array<uint64_t,4>;
    Cube cube(3);
    Bits weight[9]{};
    std::vector<Bits> independent(1<<12), covers(1<<12);
    vector<int> graphs;
    bool cov[1<<12]{};
    for (int t=0;t<256;++t) weight[size(t)][t/64] |= uint64_t(1)<<(t%64);
    for (int g=0;g<(1<<12);++g) {
        if (cube.legal(g,false)) graphs.push_back(g);
        cov[g]=cube.legal(g,true);
        for (int t=0;t<256;++t) {
            bool ok=true;
            for (int k=0;k<12;++k) {
                auto [v,i]=cube.edges[k];
                if ((g&bit(k)) && (t&bit(v)) && (t&bit(v^(1<<i)))) { ok=false;break; }
            }
            if (ok) {
                independent[g][t/64] |= uint64_t(1)<<(t%64);
                int u=t^255;
                covers[g][u/64] |= uint64_t(1)<<(u%64);
            }
        }
    }
    std::array<std::map<int,int>,2> counts;
    for (size_t ai=0;ai<graphs.size();++ai) for (size_t bi=0;bi<=ai;++bi) {
        int a=graphs[ai],b=graphs[bi],base=size(a)+size(b);
        if (base<13) continue;
        const Bits& upper=independent[a&b];
        const Bits& lower=covers[4095^(a|b)];
        int mult=ai==bi ? 1:2;
        for (int total=21;total<=std::min(24,base+8);++total) {
            const Bits& w=weight[total-base];
            int any=0,covered=0;
            for (int chunk=0;chunk<4;++chunk) {
                uint64_t valid=upper[chunk]&w[chunk];
                any+=__builtin_popcountll(valid);
                if (cov[a] && cov[b]) covered+=__builtin_popcountll(valid&lower[chunk]);
            }
            counts[0][total]+=mult*any;
            counts[1][total]+=mult*covered;
        }
    }
    return counts;
}
// Enumerate minimal sets hitting all 24 faces.  The earliest chosen edge
// in the next uncovered face determines a unique child of the search.
static vector<Mask> maximal_graphs(const Cube& c) {
    vector<Mask> result;
    auto visit=[&](auto&& self,Mask chosen,Mask forbidden)->void {
        Mask private_edges=0,branch=0;
        for (Mask f:c.faces) {
            Mask hit=f&chosen;
            if (hit) {
                if ((hit&(hit-1))==0) private_edges|=hit;
            } else {
                Mask options=f&~forbidden;
                if (!options) return;
                if (!branch || size(options)<size(branch)) branch=options;
            }
        }
        if (private_edges!=chosen) return;
        if (!branch) {result.push_back(~chosen); return;}
        for (;branch; branch&=branch-1) {
            Mask next=bit(first(branch));
            self(self,chosen|next,forbidden);
            forbidden|=next;
        }
    };
    visit(visit,0,0);
    std::sort(result.begin(),result.end());
    require(std::adjacent_find(result.begin(),result.end())==result.end());
    return result;
}

static void lower_surgery(const Cube& c,const vector<Table>& sym) {
    const auto graphs=maximal_graphs(c);
    std::map<int,int> census,unresolved,one_move,two_moves;
    std::set<Mask> seen;
    Search corners(c,sym,c.corners);
    for (Mask g:graphs) {
        census[size(g)]++;
        if (size(g)>=21 || seen.count(g)) continue;
        size_t previous=seen.size();
        for (const Table& t:sym)
            seen.insert(t[0][g&255]|t[1][(g>>8)&255]|t[2][(g>>16)&255]|t[3][g>>24]);
        int orbit=int(seen.size()-previous);
        bool direct=false,with_add=false;
        corners.neighbors(g,size(g),24,false,[&](Mask h) {
            if (direct) return;
            // Every previously covered face remains covered.
            for (Mask f:c.faces) if ((g&f) && !(h&f)) return;
            if (size(h)>size(g)) {direct=true;return;}
            if (with_add) return;
            for (Mask missing=~h; missing; missing&=missing-1) {
                if (c.legal(h|bit(first(missing)),false)) {with_add=true;return;}
            }
        });
        (direct ? one_move : with_add ? two_moves : unresolved)[size(g)]+=orbit;
    }
    require(unresolved.empty());
    for (const auto& [edges, count] : census) {
        if (edges < 21) {
            int direct_count = one_move.count(edges) ? one_move.at(edges) : 0;
            int neutral_count = two_moves.count(edges) ? two_moves.at(edges) : 0;
            require(direct_count + neutral_count == count);
        }
    }
    std::cout<<"maximal Q4 graphs by size";histogram(census);
    std::cout<<"maximal below 21 with direct corner improvement";histogram(one_move);
    std::cout<<"maximal below 21 requiring a neutral move before adding";histogram(two_moves);
    std::cout<<"unresolved maximal below 21 "<<unresolved.size()<<"\n";
}
int main() {
    q3_test();
    Cube cube(4);
    vector<Mask> initial=starts(cube), terminal=maxima(cube);
    auto sym=symmetries(cube);
    std::sort(initial.begin(),initial.end());
    vector<Mask> full=cube.axes;full.insert(full.end(),cube.corners.begin(),cube.corners.end());
    int q4checked=0;
    for (Mask g:initial) for (Mask m:full) for (bool covered:{false,true}) {
        int opt=-1;
        for (Mask s:subsets(m)) if (cube.legal((g&~m)|s,covered)) opt=std::max(opt,size(s));
        require(opt==matching_optimum(cube,g&~m,m,covered));
        ++q4checked;
    }
    std::cout<<"Q4 prescribed-empty-start matching checks "<<q4checked<<"\n";
    lower_surgery(cube,sym);
    auto total=totals();
    for (bool covered:{true,false}) {
        std::cout<<(covered?"covered":"any")<<" total by size"; histogram(total[covered]);
        std::map<Mask,int> dir_only;
        for (auto const& masks:{cube.axes,cube.corners,full}) {
            Search s(cube,sym,masks);
            Dist d=s.reverse(terminal,covered);
            std::map<int,int> counts,visited;
            bool got=false;
            for (auto [g,k]:d) ++visited[size(g)];
            for (Mask g:initial) {
                int k=s.step(g,d,covered).first;
                counts[k]++;
                if (masks.size()==4) dir_only[g]=k;
                if (covered && masks==cube.corners && !got && k>=0 && dir_only.at(g)<0) {
                    std::cout<<"axis-trapped corner path";
                    for (Mask h=g;;) {
                        std::cout<<" 0x"<<std::hex<<h<<std::dec<<"("<<size(h)<<")";
                        if (size(h)==24) break;
                        auto [left,next]=s.step(h,d,covered);
                        require(left==k && next!=0);h=next;--k;
                    }
                    std::cout<<'\n';got=true;
                }
            }
            if (masks.size() != 4) {
                // Validate exhaustive reachability against independent facet-pair counts.
                require(visited == total[covered]);
                require(!counts.count(-1));
            } else {
                require(counts.at(-1) == 288);
            }
            std::cout<<(covered?"covered ":"any ")<<masks.size()<<" masks; distance";
            histogram(counts);
            std::cout<<"visited by size";histogram(visited);
        }
    }
}
