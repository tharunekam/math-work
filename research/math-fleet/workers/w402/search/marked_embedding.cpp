// A successful result is a checkable list of images, never a hash verdict.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <vector>

using Word = std::uint32_t;
using Graph = std::array<Word,21>;
struct Pattern { int order, id, edges; Graph adj; };
std::vector<Pattern> certified;
int attempts, allowance;

bool extend(const Pattern& pattern, const Graph& host, Word rest, Word free,
            Graph domains, int* output) {
    if (!rest) return true;
    if (++attempts > allowance) return false;
    int pivot = -1, count = 22;
    for (Word s=rest;s;s&=s-1) {
        int v=std::countr_zero(s), d=std::popcount(domains[v]&free);
        if (!d) return false;
        if (d<count) {pivot=v;count=d;}
    }
    rest &= ~(Word(1)<<pivot);
    for (Word s=domains[pivot]&free;s;s&=s-1) {
        int v=std::countr_zero(s);
        Graph next=domains;
        for (Word u=pattern.adj[pivot]&rest;u;u&=u-1)
            next[std::countr_zero(u)] &= host[v];
        output[pivot]=v;
        if (extend(pattern,host,rest,free^(Word(1)<<v),next,output)) return true;
        if (attempts>allowance) break;
    }
    return false;
}

extern "C" void register_row(int n,int idx,const Word* adj) {
    Pattern p{n,idx,0,{}};
    for(int i=0;i<n;++i){p.adj[i]=adj[i];p.edges+=std::popcount(adj[i]);}
    certified.push_back(p);
}

extern "C" int find_row(int n,const Word* adj,int* output,int budget) {
    Graph host{};int edges=0;
    for(int i=0;i<n;++i){host[i]=adj[i];edges+=std::popcount(adj[i]);}
    const Word all=(Word(1)<<n)-1;
    for (auto it=certified.rbegin();it!=certified.rend();++it) {
        const Pattern& p=*it;
        if (p.order>n || p.edges>edges) continue;
        Graph domains{};
        bool impossible=false;
        for (int i=0;i<p.order;++i) {
            Word choices=i<2 ? Word(1)<<i : all&~Word(3);
            for(Word s=choices;s;s&=s-1){
                int j=std::countr_zero(s);
                if(std::popcount(p.adj[i])<=std::popcount(host[j])) domains[i]|=Word(1)<<j;
            }
            if(!domains[i]){impossible=true;break;}
        }
        if(impossible)continue;
        attempts=0;allowance=budget;
        if(extend(p,host,(Word(1)<<p.order)-1,all,domains,output))return p.id;
    }
    return -1;
}
