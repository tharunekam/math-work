// Refute a longest path by forcing degrees only at proven Hamiltonian endpoints.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Word=std::uint32_t;
using Graph=std::array<Word,21>;
using Path=std::array<unsigned char,21>;
constexpr Word bit(int i){return Word(1)<<i;}
int n;
Word all;
uint64_t visits, closed, unresolved, limit;
int target=3;
Graph first;
Word firstMarks;

void path_ends(const Graph &g, int tip, Word seen, int depth, Word asked, Word &bad) {
    Word next=g[tip]&~seen;
    if(depth==2 || depth==6 || depth==14) bad |= next&asked;
    if(depth==14 || (bad&asked)==asked) return;
    for(;next;next&=next-1) {
        int v=std::countr_zero(next);
        path_ends(g,v,seen|bit(v),depth+1,asked,bad);
        if((bad&asked)==asked) return;
    }
}

bool ham(const Graph &g,int tip,Word seen) {
    if (seen==all) return true;
    for(Word xs=g[tip]&~seen;xs;xs&=xs-1) {
        int v=std::countr_zero(xs);
        if(ham(g,v,seen|bit(v))) return true;
    }
    return false;
}

bool search(Graph g,Word marks) {
    if(++visits>limit)return false;
    int select=-1,score=100;Word poss=0;
    for(int i=0;i<n;++i) {
        const int deg=std::popcount(g[i]), need=(marks&bit(i))?2:target;
        if(deg>=need)continue;
        // Each endpoint of a spanning path of the current partial graph is
        // an endpoint of a longest path in the original graph.
        if(i!=0 && i!=n-1 && !ham(g,i,bit(i)))continue;
        Word choices=all & ~g[i] & ~bit(i), bad=0;
        path_ends(g,i,bit(i),0,choices,bad);
        choices &= ~bad;
        const bool maymark=deg>=2 && std::popcount(marks)<2;
        if(!choices && !maymark){++closed;return false;}
        const int branches=std::popcount(choices)+maymark;
        if(branches<score){select=i;score=branches;poss=choices;}
    }
    if(select<0) {
        if(++unresolved==1){first=g;firstMarks=marks;}
        return true;
    }
    const int deg=std::popcount(g[select]);
    if(deg>=2 && std::popcount(marks)<2 && search(g,marks|bit(select)))return true;
    for(Word xs=poss;xs;xs &= xs-1) {
        const int v=std::countr_zero(xs);
        auto child=g;child[v]|=bit(select);child[select]|=bit(v);
        if(search(child,marks))return true;
        if(visits>limit)return false;
    }
    return false;
}

int main(int argc,char**argv) {
    if(argc!=3)return 2;
    n=std::stoi(argv[1]);limit=std::stoull(argv[2]);
    if(n<3 || n>21 || !limit)return 2;
    all=bit(n)-1;Graph g{};
    for(int i=1;i<n;++i){g[i]|=bit(i-1);g[i-1]|=bit(i);}
    const bool open=search(g,0);
    std::cout<<"{\"path_vertices\":"<<n<<",\"nodes\":"<<visits<<",\"dead\":"<<closed
        <<",\"status\":\""<<(open?"unresolved":visits>limit?"incomplete":"exhausted")
        <<"\",\"marks\":"<<firstMarks<<",\"adjacency\":[";
    if(open)for(int i=0;i<n;++i)std::cout<<(i?",":"")<<first[i];
    std::cout<<"]}\n";
}
