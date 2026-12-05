// Exact completion of the union of two or three stars on the binary eight-cube.
// Usage: q8_star_clusters MASKFILE 2|3 [FIRST [LIMIT]], integer indices from zero.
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
#include <vector>

using Mask = std::uint32_t;
using Choices = unsigned __int128;
using Graph = std::array<std::uint64_t, 16>;
using Centers = std::array<int, 3>;
using Face = std::array<int, 4>;
int arity;
std::array<std::array<int, 8>, 256> incident{};
std::array<std::array<int, 28>, 256> around{};
std::vector<Face> faces;
std::set<Graph> seeds, novel;
std::vector<Graph> inputs;
std::uint64_t nodes, cases, changed, flexible, original, outside;
int active_seed;

int low(Choices a) {
    const auto lo = static_cast<std::uint64_t>(a);
    return lo ? std::countr_zero(lo) : 64 + std::countr_zero(static_cast<std::uint64_t>(a >> 64));
}
bool present(const Graph& g, int e) { return (g[e / 64] >> (e % 64)) & 1; }
void validate(const Graph& g, int count) {
    for (auto w : g) count -= std::popcount(w);
    if (count) throw std::runtime_error("wrong cube size");
    for (const auto& f : faces)
        if (std::all_of(f.begin(), f.end(), [&](int e){ return present(g,e); }))
            throw std::runtime_error("full face");
}
void print(const Graph& g) {
    for (auto it=g.rbegin(); it!=g.rend(); ++it)
        std::cout << std::hex << std::setw(16) << std::setfill('0') << *it;
    std::cout << std::dec << '\n';
}
void geometry() {
    for (int v=0; v<256; ++v) for (int i=0; i<8; ++i) {
        int m=(1<<i)-1;
        incident[v][i]=128*i + (v&m) + ((v>>(i+1))<<i);
    }
    std::array<int,256> length{};
    for (int i=0;i<8;++i) for(int j=0;j<i;++j) for(int v=0;v<256;++v) {
        int u=v^(1<<i), w=v^(1<<j), z=u^(1<<j);
        if (u<v || w<v) continue;
        for (int vertex : {v,u,w,z}) around[vertex][length[vertex]++]=int(faces.size());
        faces.push_back({incident[v][i],incident[w][i],incident[v][j],incident[u][j]});
    }
    if (faces.size()!=1792 || *std::min_element(length.begin(),length.end())!=28)
        throw std::runtime_error("wrong cube geometry");
}

struct Engine {
    const Graph& g;
    const std::array<bool,1024> on;
    std::array<int,1024> index;
    std::array<int,1792> stamp{};
    std::array<int,24> edges;
    std::array<Mask,84> clause;
    std::array<Choices,24> hits;
    Centers centers;
    int serial=0, size, nclauses, deficit, solutions;
    Mask old;
    explicit Engine(const Graph& seed):g(seed),on([&]{
        std::array<bool,1024> a{};
        for (int i=0;i<1024;++i) a[i]=present(seed,i);
        return a;}()) { index.fill(-1); }

    void found(Mask deleted, int remaining, Mask must_keep) {
        if (remaining>0) {
            // All additional deletions preserve feasibility. This leaf may impose kept
            // edges, but they need not stay kept when producing one standalone witness.
            Mask available = ((1u<<size)-1) & ~deleted;
            for (int j=0;j<remaining-1;++j) {
                Mask b=available&-available;
                deleted|=b; available^=b;
            }
        }
        ++solutions;
        if (old==deleted) { ++original; return; }
        Graph h=g;
        for (Mask t=old^deleted;t;t&=t-1) {
            int e=edges[std::countr_zero(t)]; h[e/64]^=std::uint64_t(1)<<(e%64);
        }
        if (remaining>0) {
            validate(h,683);
            std::cout<<"683-edge witness seed "<<active_seed<<" centers";
            for (int j=0;j<arity;++j) std::cout<<' '<<centers[j];
            std::cout<<' ';print(h);std::exit(0);
        }
        if (deleted&must_keep) throw std::runtime_error("inconsistent branch");
        ++changed;
        if (!seeds.contains(h)) {
            ++outside;
            if (novel.insert(h).second) {
                validate(h,682);
                if (novel.size()<=16) { std::cout<<"new neutral "; print(h); }
            }
        }
    }

    void search(Choices pending, Mask deleted, Mask must_keep, int remaining) {
        ++nodes;
        if (!pending) { found(deleted,remaining,must_keep);return; }
        if (!remaining) return;
        int lower_bound=0, best=5; Mask pack=0, branch=0;
        for (Choices t=pending;t;t&=t-1) {
            const Mask c=clause[low(t)] & ~must_keep;
            if (!c) return;
            if ((pack&c)==0) {
                pack|=c;
                if (++lower_bound>remaining) return;
            }
            int k=std::popcount(c);
            if (k<best) { branch=c;best=k; }
        }
        for (Mask options=branch;options;options&=options-1) {
            const Mask b=options&-options;
            search(pending&~hits[std::countr_zero(b)], deleted|b, must_keep, remaining-1);
            must_keep|=b;
        }
    }

    void test(Centers c) {
        centers=c;
        ++cases;++serial;size=0;nclauses=0;old=0;solutions=0;
        for (int j=0;j<arity;++j) for (int e:incident[c[j]]) {
            if (index[e]>=0) continue;
            index[e]=size;
            if (!on[e]) old|=1u<<size;
            edges[size++]=e;
        }
        deficit=std::popcount(old);
        std::fill_n(hits.begin(),size,Choices(0));
        for (int j=0;j<arity;++j) for (int f:around[c[j]]) {
            if (stamp[f]==serial) continue;
            stamp[f]=serial;
            Mask m=0;
            for (int e:faces[f]) {
                if (index[e]>=0) m|=1u<<index[e];
                else if (!on[e]) { m=0;break; }
            }
            if (!m) continue;
            if (!(m&old)) throw std::runtime_error("original graph violates clause");
            clause[nclauses]=m;
            const Choices bit=Choices(1)<<nclauses++;
            for (Mask t=m;t;t&=t-1) hits[std::countr_zero(t)]|=bit;
        }
        search((Choices(1)<<nclauses)-1,0,0,deficit);
        if (!solutions) throw std::runtime_error("original completion missing");
        flexible+=solutions>1;
        for (int j=0;j<size;++j) index[edges[j]]=-1;
    }
};
int main(int argc,char**argv) {
    if (argc<3 || argc>5) return 2;
    arity=std::stoi(argv[2]);if (arity!=2 && arity!=3) return 2;
    int first=argc>=4?std::stoi(argv[3]):0, limit=argc>=5?std::stoi(argv[4]):1000000;
    geometry();std::ifstream file(argv[1]);std::string s;
    if (!file) return 2;
    while (file>>s) {
        if (s.size()!=256) return 2;
        Graph g{};
        for (int j=0;j<16;++j) g[j]=std::stoull(s.substr((15-j)*16,16),nullptr,16);
        validate(g,682);
        if (!seeds.insert(g).second) return 2;
        inputs.push_back(g);
    }
    if (first<0 || first>=int(inputs.size()) || limit<1) return 2;
    std::vector<Centers> clusters;
    auto close=[](int x,int y){return std::popcount(unsigned(x^y))<=2;};
    for (int x=0;x<256;++x) for(int y=x+1;y<256;++y) {
        if (arity==2) { if (close(x,y)) clusters.push_back({x,y,-1});continue; }
        for(int z=y+1;z<256;++z)
            if (int(close(x,y))+int(close(y,z))+int(close(z,x))>=2)
                clusters.push_back({x,y,z});
    }
    std::cout<<"arity "<<arity<<" connected center sets per seed "<<clusters.size()<<std::endl;
    int stop=std::min(int(inputs.size()),first+limit);
    for (active_seed=first;active_seed<stop;++active_seed) {
        Engine solver(inputs[active_seed]);
        auto before=original;
        for (auto c:clusters) solver.test(c);
        if (original-before!=clusters.size()) throw std::runtime_error("original completion count");
        std::cout<<"through seed "<<active_seed<<" cases "<<cases<<" nodes "<<nodes
                 <<" flexible "<<flexible<<" changed "<<changed<<" outside "<<outside
                 <<" unique new "<<novel.size()<<std::endl;
    }
    std::cout<<"Complete, no 683-edge improvement.\n";
}
