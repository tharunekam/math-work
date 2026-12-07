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

std::array<int,21> distances(const Graph& g,int root) {
    std::array<int,21> dist; dist.fill(99);
    std::array<int,21> queue{}; queue[0]=root; dist[root]=0;
    int count=1;
    for(int i=0;i<count;++i) {
        const int v=queue[i];
        for(Word r=g[v];r;r&=r-1) {
            int u=std::countr_zero(r);
            if(dist[u]==99) { dist[u]=dist[v]+1;queue[count++]=u; }
        }
    }
    return dist;
}

void remove_endpoints(const Graph&g,int v,Word used,int depth,Word& choices) {
    Word next=g[v]&~used;
    if(depth==2 || depth==6 || depth==14) choices&=~next;
    if(depth==14)return;
    for(;next && choices;next&=next-1) {
        const int y=std::countr_zero(next);
        remove_endpoints(g,y,used|bit(y),depth+1,choices);
    }
}

struct Frame {
    Word high=0,saturated=0,deficient=0;
    int closed=-1;
    std::array<int,21> da{},db{};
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
        da=distances(g,0); db=distances(g,1);
        if(da[1]<distance)closed=23;
    }
    Word options(const Graph&g,int n,int x,int distance) const {
        Word choices=(bit(n)-1)&~(saturated|g[x]|bit(x));
        for(Word r=choices;r;r&=r-1) {
            const int y=std::countr_zero(r);
            if(std::min(da[x]+db[y],da[y]+db[x])+1<distance) choices&=~bit(y);
        }
        remove_endpoints(g,x,bit(x),0,choices);
        return choices;
    }
};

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

struct Search {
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
        for(Word r=a.deficient;r;r&=r-1){
            int x=std::countr_zero(r),degree=std::popcount(g[x]),missing=quota(x)-degree;
            Word choices=a.options(g,n,x,distance);
            int slack=std::popcount(choices)+21-n-missing;
            if(slack<0){out.emit(x,a.deficient);return;}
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
        if(actions.empty())throw std::runtime_error("found a completion");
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
    if(argc!=5)return 2;
    const int distance=std::stoi(argv[1]);
    if(distance<2 || distance>9)return 2;
    Output output(argv[3],argv[4]);Search search{distance,std::stoi(argv[2])!=0,output};
    Graph seed{};int previous=0;
    for(int i=2;i<distance+1;++i){add(seed,previous,i);previous=i;}
    add(seed,previous,1);
    search.check(seed,distance+1);output.finish();
    std::cout<<"{\"distance\":"<<distance<<",\"states\":"<<output.nodes<<",\"bits\":"<<output.bits<<",\"bytes\":"<<(output.bits+7)/8<<",\"ranks\":[";
    for(int i=0;i<22;++i)std::cout<<(i?",":"")<<output.ranks[i];
    std::cout<<"]}\n";
}
