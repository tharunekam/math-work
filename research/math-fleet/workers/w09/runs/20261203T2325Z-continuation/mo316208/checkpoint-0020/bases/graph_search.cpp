#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <set>
#include <vector>
using Mask = __uint128_t;
static int first(Mask mask) {
    uint64_t low=uint64_t(mask);
    return low ? std::countr_zero(low) : 64+std::countr_zero(uint64_t(mask>>64));
}
static int pop(Mask mask) {
    return std::popcount(uint64_t(mask))+std::popcount(uint64_t(mask>>64));
}
static Mask bit(int k) { return Mask(1) << k; }
struct Graph {
    int n; int64_t denominator;
    Mask neighbors[128]{}; int64_t w[128][128]{};
    bool build(int size,int64_t d) {
        n=size; denominator=d;
        int total=0;
        for(int x=0;x<n;x++) {
            neighbors[x]=0;
            for(int y=0;y<n;y++) if(x!=y) {
                int diff=(x-y)*(x+y+2);
                if(d%diff==0) {neighbors[x]|=bit(y);w[x][y]=d/diff;}
            }
            int deg=pop(neighbors[x]);
            if(deg < (x<n-2?2:1))return false;
            total+=deg;
        }
        neighbors[n-1]&=~bit(n-2); neighbors[n-2]&=~bit(n-1);
        return total>=4*n;
    }
};
struct Search {
    Graph g; int route[128]{};
    std::mt19937_64 rng;
    uint64_t nodes=0,leaves=0, stop=0;
    bool try_walk(int steps) {
        struct Move {int l,r;int64_t delta;};
        int n=g.n,a[128],pos[128];int64_t prefix[128];
        std::copy(route,route+n,a);
        for(int step=0;step<steps;step++) {
            prefix[0]=0;pos[a[0]]=0;
            for(int k=1;k<n;k++) {pos[a[k]]=k;prefix[k]=prefix[k-1]+g.w[a[k-1]][a[k]];}
            int64_t total=prefix[n-1];
            auto win=[&](){std::copy(a,a+n,route);return true;};
            if(total==0)return win();
            std::vector<Move> moves;
            for(int i=1;i<n-2;i++) {
                Mask adj=g.neighbors[a[i-1]];
                while(adj) {
                    int b=first(adj),j=pos[b];adj&=adj-1;
                    if(j<=i||j>=n-1||!(g.neighbors[a[i]]&bit(a[j+1])))continue;
                    int64_t delta=g.w[a[i-1]][a[j]]+g.w[a[i]][a[j+1]]-g.w[a[i-1]][a[i]]-g.w[a[j]][a[j+1]]-2*(prefix[j]-prefix[i]);
                    if(delta==-total){std::reverse(a+i,a+j+1);return win();}
                    moves.push_back({i,j,delta});
                }
            }
            if(moves.empty())return false;
            for(size_t j=0;j<moves.size();j++) {
                const auto &v=moves[j];
                for(size_t k=0;k<j;k++) {
                    const auto &u=moves[k];
                    if(u.r+1>=v.l || total+u.delta+v.delta!=0)continue;
                    std::reverse(a+u.l,a+u.r+1);std::reverse(a+v.l,a+v.r+1);return win();
                }
            }
            auto selected=moves[rng()%moves.size()];
            if(rng()%3==0) {
                auto alt=moves[rng()%moves.size()];
                if(std::abs(total+alt.delta)<std::abs(total+selected.delta))selected=alt;
            }
            std::reverse(a+selected.l,a+selected.r+1);
        }
        return false;
    }
    int walk_budget=0;
    bool dfs(int x,int depth,Mask unused,int64_t cost) {
        if(++nodes>stop)return false;
        if(unused==0) {
            int y=g.n-1;
            if(!(g.neighbors[x]&bit(y)))return false;
            leaves++;
            route[depth]=y;
            if(cost+g.w[x][y]==0)return true;
            if(walk_budget-->0)return try_walk(160);
            return false;
        }
        Mask choices=g.neighbors[x]&unused;
        if(!choices || !(g.neighbors[g.n-1]&unused))return false;
        Mask interior=unused;
        Mask still=unused|bit(x)|bit(g.n-1);
        while(interior) {
            int v=first(interior); interior&=interior-1;
            Mask near=g.neighbors[v]&still;
            int deg=pop(near);
            if(deg<2)return false;
            if(deg==2 && (near&bit(x)))choices&=bit(v);
        }
        int order[128],count=0;
        while(choices) {
            int y=first(choices);choices&=choices-1;
            order[count++]=y;
        }
        std::shuffle(order,order+count,rng);
        for(int k=0;k<count;k++) {
            int y=order[k]; route[depth]=y;
            if(dfs(y,depth+1,unused^bit(y),cost+g.w[x][y]))return true;
            if(nodes>=stop)break;
        }
        return false;
    }
};
int main(int argc,char**argv) {
    int n=std::atoi(argv[1]), work=std::atoi(argv[2]), seed=argc>3?std::atoi(argv[3]):1;
    Search s; s.rng.seed(n*137+seed); s.route[0]=n-2;
    std::set<int64_t> denominators;
    for(int64_t a=1;a<=512;a*=2)for(int b=1;b<=243;b*=3)
    for(int c=1;c<=125;c*=5)for(int d=1;d<=49;d*=7)
    for(int e : {1,11,13,17,19,11*13}) {
        int64_t v=a*b*c*d*e;
        if(v<20000000 && s.g.build(n,v))denominators.insert(v);
    }
    std::vector<int64_t> ds(denominators.begin(),denominators.end());
    if(ds.empty())return 2;
    size_t max=std::min(ds.size(),size_t(300));
    for(int attempt=0;attempt<work;attempt++) {
        int64_t d=ds[attempt<32?attempt%max:std::min(s.rng()%max,s.rng()%max)];
        s.g.build(n,d);
        s.stop=s.nodes+250000; s.walk_budget=3;
        if(s.dfs(n-2,1,bit(n-2)-1,0)) {
            std::printf("%d %ld %lu %lu",n,d,s.nodes,s.leaves);
            for(int i=0;i<n;i++)std::printf(" %d",s.route[i]+1);
            std::puts("");return 0;
        }
    }
    std::fprintf(stderr,"n=%d no sample %lu nodes %lu terminal paths\n",n,s.nodes,s.leaves);
    return 1;
}
