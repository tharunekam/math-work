// Generate a preorder advice stream for an exhaustive positive-edge search on at
// most 21 vertices with two marked, nonadjacent degree-two vertices. Only the
// rank of a deficient pivot is serialized. The verifier reconstructs its children.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::uint32_t;
using Graph = std::array<Word,21>;
constexpr Word bit(int i) { return Word(1) << i; }
int quota(int i) { return i < 2 ? 2 : 3; }
void add(Graph& g,int i,int j) { g[i]|=bit(j); g[j]|=bit(i); }

int last_depth = 6;

void remove_endpoints(const Graph&g,int v,Word used,int depth,Word& choices) {
    Word next=g[v]&~used;
    if(depth==2 || depth==6 || (last_depth==14 && depth==14)) choices&=~next;
    if(depth==last_depth)return;
    for(;next && choices;next&=next-1) {
        const int y=std::countr_zero(next);
        remove_endpoints(g,y,used|bit(y),depth+1,choices);
    }
}

struct Frame {
    Word high=0,saturated=0,deficient=0;
    int closed=-1;
    Frame(const Graph&g,int n,int distance) {
        for(int i=0;i<n;++i) {
            int degree=std::popcount(g[i]);
            if(degree>=4) high|=bit(i);
            if(degree<quota(i)) deficient|=bit(i);
        }
        for(int i=0;i<n;++i) {
            const int degree=std::popcount(g[i]);
            if(degree>=4 && (g[i]&3)){closed=21;return;}
            if(degree>=4 && (g[i]&high)){closed=22;return;}
            if((i<2 && degree>=2) || (degree>=3 && (g[i]&(3|high))))saturated|=bit(i);
        }
    }
    Word options(const Graph&g,int n,int x,int distance) const {
        Word choices=(bit(n)-1)&~(saturated|g[x]|bit(x));
        if (x<2) choices &= ~3U;
        remove_endpoints(g,x,bit(x),0,choices);
        return choices;
    }
};

// An external neighbor shared by x and y would close a simple path between
// x and y of length 2, 6, or 14 into a forbidden cycle. Without one of these
// paths the two vertices can still share at most one external neighbor.
bool endpoint(const Graph& g, int v, int y, Word seen, int remaining) {
    if (remaining == 1) return (g[v] & bit(y)) != 0;
    for (Word r = g[v] & ~seen & ~bit(y); r; r &= r-1) {
        int w = std::countr_zero(r);
        if (endpoint(g, w, y, seen | bit(w), remaining-1)) return true;
    }
    return false;
}

struct Demand { int vertex; int needed; };
struct Packing {
    std::vector<Demand> vertices;
    std::array<Word,21> permits{};
    int room;
    std::uint64_t trials=0;
    bool close(int i, Word taken, int lower, int still) {
        if (lower>room) return true;
        for (; i < int(vertices.size()) && lower+still>room; ++i) {
            const int cost = std::popcount(taken & permits[i]);
            const int weight = vertices[i].needed;
            still -= weight;
            ++trials;
            if (weight>cost && close(i+1,taken|bit(i),lower+weight-cost,still)) return true;
        }
        return false;
    }
};
int packing_length = 6;
std::uint64_t packing_closes=0,packing_trials=0;
bool packing_impossible(const Graph& g, int n, std::vector<Demand> d) {
    int sum=0;
    for(auto x:d) sum+=x.needed;
    if(sum<=21-n || d.size()<2) return false;
    std::sort(d.begin(),d.end(),[](Demand x,Demand y){
        return x.needed>y.needed || (x.needed==y.needed && x.vertex<y.vertex);
    });
    Packing packing{std::move(d),{},21-n};
    for (int j=1;j<int(packing.vertices.size());++j) for(int i=0;i<j;++i){
        int x=packing.vertices[i].vertex,y=packing.vertices[j].vertex;
        bool forbidden=(g[x]&g[y]) != 0;
        if(!forbidden && packing_length>=6 && n>=7) forbidden=endpoint(g,x,y,bit(x),6);
        if(!forbidden && packing_length>=14 && last_depth==14 && n>=15) forbidden=endpoint(g,x,y,bit(x),14);
        if(!forbidden) packing.permits[j]|=bit(i);
    }
    bool result=packing.close(0,0,0,sum);
    packing_trials+=packing.trials;
    return result;
}

struct Output {
    std::ofstream raw,packed;
    unsigned pending=0,used=0;
    std::uint64_t nodes=0,bits=0;
    std::array<std::uint64_t,22> ranks{};
    Output(const char* source,const char* compact):raw(source,std::ios::binary),packed(compact,std::ios::binary){}
    void emit(int x,Word eligible) {
        raw.put(static_cast<char>(x));++nodes;
        if(x>=21)return;
        if(!(eligible&bit(x)))throw std::logic_error("pivot is not deficient");
        unsigned rank=std::popcount(eligible&(bit(x)-1));
        unsigned width=std::bit_width(static_cast<unsigned>(std::popcount(eligible)-1));
        ++ranks[rank];bits+=width;
        pending|=rank<<used;used+=width;
        if(used>=8){packed.put(static_cast<char>(pending&255));pending>>=8;used-=8;}
    }
    void finish(){if(used)packed.put(static_cast<char>(pending));raw.flush();packed.flush();if(!raw||!packed)throw std::runtime_error("advice stream write");}
};

bool find_cycle(const Graph& graph, int root, int v, Word seen,
                std::array<int,16>& path, int count) {
    if (count==16) return (graph[v]&bit(root))!=0;
    for (Word available=graph[v]&~seen; available; available&=available-1) {
        int w=std::countr_zero(available);
        if (w<=root) continue;
        path[count]=w;
        if (find_cycle(graph,root,w,seen|bit(w),path,count+1)) return true;
    }
    return false;
}

struct Search {
    std::ofstream& terminals;
    std::uint64_t leaves=0;
    int distance;
    bool singleton;
    Output& out;
    Word group(const Graph&g,Word choices) const {
        int x=std::countr_zero(choices);Word result=bit(x);
        if(!singleton && x>=2)for(Word r=choices&~3U;r;r&=r-1) {
            int j=std::countr_zero(r);if(g[j]==g[x])result|=bit(j);
        }
        return result;
    }
    bool viable(const Graph&g,int n) const {
        Frame a(g,n,distance);
        if(a.closed>=0)return false;
        for(Word r=a.deficient;r;r&=r-1){
            int x=std::countr_zero(r), missing=quota(x)-std::popcount(g[x]);
            if(std::popcount(a.options(g,n,x,distance))+21-n<missing)return false;
        }
        return true;
    }
    template<class F> void fill(Graph g,int n,int x,Word choices,int missing,F& next) const {
        if(!missing){next(g,n);return;}
        if(std::popcount(choices)+21-n<missing)return;
        if(!choices){for(int y=n;y<n+missing;++y)add(g,x,y);next(g,n+missing);return;}
        Word same=group(g,choices),rest=choices&~same;
        fill(g,n,x,rest,missing,next);
        for(int used=1;same && used<=missing;++used){
            int y=std::countr_zero(same);same&=same-1;
            Word available=bit(y);remove_endpoints(g,x,bit(x),0,available);
            if(!available)break;
            add(g,x,y);fill(g,n,x,rest,missing-used,next);
        }
    }
    struct Action {int x;Word available;int missing,score;};
    void check(const Graph&g,int n) {
        Frame a(g,n,distance);
        if(a.closed>=0){out.emit(a.closed,0);return;}
        std::vector<Action> actions;
        std::vector<Demand> demands;
        for(Word r=a.deficient;r;r&=r-1){
            int x=std::countr_zero(r),degree=std::popcount(g[x]),missing=quota(x)-degree;
            Word choices=a.options(g,n,x,distance);
            int slack=std::popcount(choices)+21-n-missing;
            if(slack<0){out.emit(x,a.deficient);return;}
            int fresh=missing-std::popcount(choices);
            if(fresh>0)demands.push_back({x,fresh});
            std::array<int,4> ways{1,0,0,0};
            for(Word left=choices;left;){
                Word same=group(g,left);left&=~same;
                const auto previous=ways;
                for(int t=1;t<=missing;++t)for(int k=1;k<=std::min(t,std::popcount(same));++k)
                    ways[t]+=previous[t-k];
            }
            int branches=0;
            for(int k=std::max(0,missing-(21-n));k<=missing;++k)branches+=ways[k];
            int score=512*branches+16*slack+4*(3-std::min(3,std::popcount(g[x]&a.high)))+degree;
            actions.push_back({x,choices,missing,score});
        }
        if(packing_impossible(g,n,std::move(demands))){++packing_closes;out.emit(26,0);return;}
        if (actions.empty()) {
            std::array<int,16> path{};
            bool found=false;
            for (int root=0; root<n && !found; ++root) {
                path[0]=root;
                found=find_cycle(g,root,root,bit(root),path,1);
            }
            if (!found) throw std::runtime_error("found a counterexample");
            terminals << n;
            for (int i=0;i<n;++i) terminals << ' ' << g[i];
            for (int v:path) terminals << ' ' << v;
            terminals << '\n';
            ++leaves;
            out.emit(24,0);
            return;
        }
        std::sort(actions.begin(),actions.end(),[](const Action& l,const Action& r){return l.score<r.score||(l.score==r.score&&l.x<r.x);});
        int best=-1;std::uint64_t lowest=UINT64_MAX;
        for(int i=0;i<std::min(5,static_cast<int>(actions.size()));++i){
            const auto& p=actions[i];
            if(i>0 && p.score/512>16)continue;
            unsigned surviving=0,children=0;
            auto preview=[&](const Graph&child,int k){++children;surviving+=viable(child,k);};
            fill(g,n,p.x,p.available,p.missing,preview);
            std::uint64_t metric=surviving*100000ULL+children*512+p.score%512;
            if(metric<lowest){lowest=metric;best=i;}
            if(!surviving && children<=1)break;
        }
        const auto& p=actions.at(best);
        out.emit(p.x,a.deficient);
        auto next=[this](const Graph&child,int k){check(child,k);};
        fill(g,n,p.x,p.available,p.missing,next);
    }
};

int main(int argc,char**argv){
    if (argc!=4) return 2;
    packing_length=std::stoi(argv[3]);
    last_depth=std::stoi(argv[1]);
    if (last_depth!=6 && last_depth!=14) return 2;
    std::string directory=argv[2];
    Output output((directory+"/advice.raw").c_str(),(directory+"/advice.bin").c_str());
    std::ofstream terminals(directory+"/terminals.txt");
    Search search{terminals,0,0,false,output};
    Graph seed{};
    search.check(seed,2);
    output.finish();
    terminals.close();
    std::cout<<"states "<<output.nodes<<" bits "<<output.bits<<" terminal C16 "<<search.leaves<<" packing-closures "<<packing_closes<<" subset-trials "<<packing_trials<<"\n";
}
