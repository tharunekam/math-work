// Search positive-edge rooted subgraphs.  All vertices currently named are real,
// leaving one canonical branch for a specified number of previously unnamed neighbors.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#ifdef W402_MEMO
#include "memo.hpp"
#endif

using Word=std::uint32_t;
using Graph=std::array<Word,21>;
constexpr Word bit(int i) {return Word(1)<<i;}
int bound;
int longest;
std::uint64_t nodes,dead,limit;
bool stopped;
Graph witness;
Word witnessLow;
int witnessN;

void path_ends(const Graph&g,int tip,Word seen,int depth,Word asked,Word&bad) {
    Word next=g[tip]&~seen;
    if(depth==2 || depth==6 || depth==14 || depth+2>longest)bad|=next&asked;
    if(depth>=bound-2 || (bad&asked)==asked)return;
    for(;next;next&=next-1) {
        int v=std::countr_zero(next);
        path_ends(g,v,seen|bit(v),depth+1,asked,bad);
        if((bad&asked)==asked)return;
    }
}
void add(Graph&g,int i,int j){g[i]|=bit(j);g[j]|=bit(i);}
Word available(const Graph&g,int i,Word choices) {
    choices &= ~g[i]&~bit(i);
    Word no=0;path_ends(g,i,bit(i),0,choices,no);
    return choices&~no;
}

bool search(const Graph&,int,Word);
bool neighbors(Graph g,int n,Word low,int i,Word choices,int deficit) {
    if(stopped)return false;
    if(deficit<=0)return search(g,n,low);
    if(std::popcount(choices)+bound-n<deficit)return false;
    if(!choices) {
        for(int j=n;j<n+deficit;++j)add(g,i,j);
        return search(g,n+deficit,low);
    }
    int v=std::countr_zero(choices);Word twins=0;
    for(Word rest=choices;rest;rest&=rest-1) {
        int j=std::countr_zero(rest);
        if(g[j]==g[v])twins|=bit(j);
    }
    choices &= ~twins;
    if(neighbors(g,n,low,i,choices,deficit))return true;
    for(int cnt=1;twins && cnt<=deficit;++cnt) {
        int j=std::countr_zero(twins);twins&=twins-1;
        if(!available(g,i,bit(j)))break;
        add(g,i,j);
        if(neighbors(g,n,low,i,choices,deficit-cnt))return true;
    }
    return false;
}

bool search(const Graph&g,int n,Word low) {
    if(++nodes>limit){stopped=true;return false;}
    #ifdef W402_MEMO
    if(memo::seen(g,n,low))return false;
    #endif
    Word unmarked=(bit(n)-1)&~low;
    Word targets=unmarked;
#ifdef W402_MAX3
    for(int j=0;j<n;++j)if(std::popcount(g[j])==3)targets &= ~bit(j);
#endif
    int best=99,pivot=-1;Word choices=0;
    const bool mayLow=std::popcount(low)<2;
    for(Word xs=unmarked;xs;xs&=xs-1) {
        int i=std::countr_zero(xs),d=std::popcount(g[i]);
        if(d>=3)continue;
        Word poss=available(g,i,targets);
        int slack=std::popcount(poss)+bound-n-(3-d);
        if(slack < (mayLow?-1:0)){++dead;return false;}
        if(slack<best){best=slack;pivot=i;choices=poss;}
    }
    if(pivot<0){witness=g;witnessLow=low;witnessN=n;return true;}
    int current=std::popcount(g[pivot]);
    if(mayLow && neighbors(g,n,low|bit(pivot),pivot,choices,2-current))return true;
    return !stopped && neighbors(g,n,low,pivot,choices,3-current);
}

int main(int argc,char**argv) {
    if(argc!=4)return 2;
    longest=std::stoi(argv[3]);
    bound=std::stoi(argv[1]);limit=std::stoull(argv[2]);
    if(bound<3 || bound>21 || limit<1)return 2;
    if(longest<3 || longest>bound || longest==4 || longest==8 || longest==16)return 2;
    Graph start{};for(int j=0;j<longest;++j)add(start,j,(j+1)%longest);
    bool found=search(start,longest,0);
    std::cout<<"{\"bound\":"<<bound<<",\"longest_cycle\":"<<longest<<",\"states\":"<<nodes<<",\"dead\":"<<dead
      <<",\"status\":\""<<(found?"counterexample":stopped?"incomplete":"exhausted")
      <<"\""
      #ifdef W402_MEMO
      <<",\"representatives\":"<<memo::items.size()<<",\"iso_hits\":"<<memo::hits
      #endif
      <<",\"witness_low\":"<<witnessLow<<",\"adjacency\":[";
    if(found)for(int i=0;i<witnessN;++i)std::cout<<(i?",":"")<<witness[i];
    std::cout<<"]}\n";
}
