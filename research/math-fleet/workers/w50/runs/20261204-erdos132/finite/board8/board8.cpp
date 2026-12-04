// Exact rooted-diameter palette and clique enumeration on two 8-by-8 boards.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
using Table = std::array<std::array<Mask,64>,148>;
static Mask bit(int v) { return Mask{1} << v; }
static int pop(Mask p) { return __builtin_popcountll(p); }
static int first(Mask p) { return __builtin_ctzll(p); }
struct Counters { std::uint64_t roots=0, palettes=0, graphs=0, cliques=0; };

struct Search {
    int metric, n, diameter, a, b, q[64][64];
    Table shell{};
    std::array<Mask,64> adj{};
    std::vector<int> eligible, palette;
    Counters count;
    Search(int m,int size):metric(m),n(size) {
        for(int i=0;i<64;i++)for(int j=0;j<64;j++){
            int dx=i%8-j%8, dy=i/8-j/8;
            q[i][j]=dx*dx+metric*dx*dy+dy*dy;
            if(i!=j) shell[q[i][j]][i]|=bit(j);
        }
    }
    int transform(int v,int k) const {
        int x=v%8,y=v/8;
        if(k&1) std::swap(x,y);
        if(k&2) {x=7-x;y=7-y;}
        if(k&4) x=7-x;
        return x+8*y;
    }
    bool representative(int i,int j) const {
        for(int k=0;k<(metric==0?8:4);k++){
            int v=transform(i,k),w=transform(j,k);
            if(std::minmax(v,w)<std::minmax(i,j)) return false;
        }
        return true;
    }
    void recount(Mask chosen) {
        ++count.cliques;
        int hist[148]={};
        for(Mask u=chosen;u;u&=u-1)
            for(Mask v=u&(u-1);v;v&=v-1)
                ++hist[q[first(u)][first(v)]];
        int rare=0;
        for(int v:hist)rare+=(v>0 && v<=n);
        if(rare<2){
            std::cout<<"witness n="<<n<<" metric="<<metric<<" mask="<<chosen<<std::endl;
            std::exit(1);
        }
    }
    void cliques(Mask chosen,Mask pool,int need) {
        while (pop(pool)>=need) {
            int v=first(pool); pool^=bit(v);
            if(need==1) recount(chosen|bit(v));
            else cliques(chosen|bit(v),pool&adj[v],need-1);
        }
    }
    void inspect(Mask pool) {
        ++count.graphs;
        // Removing vertices of degree less than n-3 preserves every (n-2)-clique.
        for(Mask u=pool;u;u&=u-1){
            int i=first(u);
            Mask near=shell[diameter][i];
            for(int c:palette) near|=shell[c][i];
            adj[i]=near;
        }
        bool changed;
        do {
            changed=false;
            for(Mask u=pool;u;u&=u-1){
                int i=first(u);
                if(pop(pool&adj[i])<n-3){pool^=bit(i);changed=true;}
            }
        } while(changed && pop(pool)>=n-2);
        if(pop(pool)>=n-2)cliques(bit(a)|bit(b),pool,n-2);
    }
    void choose(int start,int need,Mask pa,Mask pb) {
        if(need==0){
            ++count.palettes;
            Mask pool=pa&pb;
            if(pop(pool)>=n-2)inspect(pool);
            return;
        }
        for(int i=start; i+need<=int(eligible.size());i++){
            int c=eligible[i];palette.push_back(c);
            choose(i+1,need-1,pa|shell[c][a],pb|shell[c][b]);
            palette.pop_back();
        }
    }
    void run(){
        for(a=0;a<64;a++)for(b=a+1;b<64;b++){
            if(!representative(a,b))continue;
            diameter=q[a][b];
            Mask lens=0;
            for(int i=0;i<64;i++)if(q[a][i]<=diameter && q[b][i]<=diameter)lens|=bit(i);
            if(pop(lens)<n)continue;
            ++count.roots;
            int full[148]={};
            for(Mask u=lens;u;u&=u-1)
                for(Mask v=u&(u-1);v;v&=v-1)++full[q[first(u)][first(v)]];
            eligible.clear();palette.clear();
            for(int c=1;c<diameter;c++)if(full[c]>n)eligible.push_back(c);
            int cap=(n*(n-1)/2-1)/(n+1);
            choose(0,std::min(cap,int(eligible.size())),shell[diameter][a],shell[diameter][b]);
        }
        std::cout<<metric<<" "<<n<<" "<<count.roots<<" "<<count.palettes
                 <<" "<<count.graphs<<" "<<count.cliques<<" 0"<<std::endl;
    }
};
int main(int argc,char**argv) {
    int low=argc>1?std::atoi(argv[1]):5,high=argc>2?std::atoi(argv[2]):20;
    if(low<4||high>64||low>high)return 2;
    std::cout<<"cross_term n diameter_roots palettes anchor_feasible_graphs recounted zero_counterexamples"<<std::endl;
    for(int n=low;n<=high;n++)for(int metric=0;metric<=1;metric++)Search(metric,n).run();
}
