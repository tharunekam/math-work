// Enumerate subgraphs with two marked degree-two vertices and all other degrees at least three.
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>

using Word = std::uint32_t;
using Graph = std::array<Word,21>;
constexpr Word bit(int i) { return Word{1} << i; }
constexpr int need(int v) { return v < 2 ? 2 : 3; }
int n;
Word full;
std::uint64_t nodes, rejected, shortages, limit;
bool stopped;
Graph witness;

void insert(Graph &g,int v,int w) {
    g[v] |= bit(w);
    g[w] |= bit(v);
}

// Every adjacent pair is undirected. At the relevant depth, one additional
// vertex would complete an old simple path of length 3, 7, or 15.
void ends(const Graph &g,int tip,Word seen,int depth,Word asked,Word &bad) {
    Word next=g[tip] & ~seen;
    if (depth==2 || depth==6 || depth==14) bad |= next & asked;
    if (depth==14 || (bad & asked)==asked) return;
    while(next) {
        const int v=std::countr_zero(next);
        next &= next-1;
        ends(g,v,seen|bit(v),depth+1,asked,bad);
        if ((bad&asked)==asked) return;
    }
}

Word available(const Graph &g,int v,Word asks) {
    const Word candidates=asks & ~g[v] & ~bit(v);
    Word bad=0;
    ends(g,v,bit(v),0,candidates,bad);
    return candidates & ~bad;
}

bool visit(const Graph &g);

bool choose(const Graph &g,int root,Word candidates,int deficit) {
    if (stopped) return false;
    if (deficit==0) return visit(g);
    if (std::popcount(candidates)<deficit) return false;
    const int representative=std::countr_zero(candidates);
    Word twins=0;
    for(Word xs=candidates;xs;xs&=xs-1) {
        const int v=std::countr_zero(xs);
        if (g[v]==g[representative] && need(v)==need(representative)) twins|=bit(v);
    }
    const Word rest=candidates & ~twins;
    Graph child=g;
    if (choose(child,root,rest,deficit)) return true;
    for(int k=1;twins && k<=deficit;++k) {
        const int v=std::countr_zero(twins);
        twins &= twins-1;
        if (!available(child,root,bit(v))) {++rejected; break;}
        insert(child,root,v);
        if (choose(child,root,rest,deficit-k)) return true;
    }
    return false;
}

bool visit(const Graph &g) {
    if (++nodes>limit) {stopped=true;return false;}
    int pivot=-1, best=99;
    Word legal=0;
    for (int v=0;v<n;++v) {
        const int deficit=need(v)-std::popcount(g[v]);
        if (deficit<=0) continue;
        const Word poss=available(g,v,full);
        const int slack=std::popcount(poss)-deficit;
        if (slack<0){++shortages;return false;}
        if (slack<best){pivot=v;best=slack;legal=poss;}
    }
    if (pivot<0) {witness=g;return true;}
    return choose(g,pivot,legal,need(pivot)-std::popcount(g[pivot]));
}

int main(int argc,char **argv) {
    if (argc!=3) return 2;
    n=std::stoi(argv[1]);limit=std::stoull(argv[2]);if (n<3 || n>21 || !limit) return 2;
    full=bit(n)-1;
    const auto start=std::chrono::steady_clock::now();
    const bool found=visit(Graph{});
    const auto seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout<<"{\"order\":"<<n<<",\"states\":"<<nodes<<",\"shortages\":"<<shortages
             <<",\"rejected_additions\":"<<rejected<<",\"seconds\":"<<seconds
             <<",\"status\":\""<<(found?"counterexample":stopped?"incomplete":"exhausted")<<"\",\"adjacency\":[";
    if (found) for(int i=0;i<n;++i) std::cout<<(i?",":"")<<witness[i];
    std::cout<<"]}\n";
    return 0;
}
