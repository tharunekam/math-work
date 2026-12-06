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
int bound, defectCount;
bool cubic, highRoot, sparseMinimal;
int distanceBound;
Word marks;
std::uint64_t nodes,dead,limit;
bool stopped;
Graph witness;
Word witnessLow;
int witnessN;

void path_ends(const Graph&g,int tip,Word seen,int depth,Word asked,Word&bad) {
    Word next=g[tip]&~seen;
    if(depth==2 || depth==6 || depth==14)bad|=next&asked;
    if(depth==14 || (bad&asked)==asked)return;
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


std::array<int,21> distances(const Graph&g,int start) {
    std::array<int,21> dist;dist.fill(99);
    std::array<int,21> q{};q[0]=start;dist[start]=0;int count=1;
    for(int j=0;j<count;++j) {
        int v=q[j];
        for(Word xs=g[v];xs;xs&=xs-1){
            int w=std::countr_zero(xs);
            if(dist[w]==99){dist[w]=dist[v]+1;q[count++]=w;}
        }
    }
    return dist;
}
bool solve(const Graph&,int);
int need(int i) { return i<defectCount ? 2 : (highRoot && i==defectCount ? 4 : 3); }
bool add_options(Graph g,int n,int i,Word choices,int deficit) {
    if(stopped)return false;
    if(deficit==0)return solve(g,n);
    if(std::popcount(choices)+bound-n<deficit)return false;
    if(!choices){
        for(int j=n;j<n+deficit;++j)add(g,i,j);
        return solve(g,n+deficit);
    }
    int rep=std::countr_zero(choices);Word twins=0;
    for(Word s=choices;s;s&=s-1){
        int j=std::countr_zero(s);
        if(g[j]==g[rep] && need(j)==need(rep))twins|=bit(j);
    }
    const Word other=choices&~twins;
    if(add_options(g,n,i,other,deficit))return true;
    for(int c=1;twins && c<=deficit;++c){
        int j=std::countr_zero(twins);twins&=twins-1;
        if(!available(g,i,bit(j)))break;
        add(g,i,j);
        if(add_options(g,n,i,other,deficit-c))return true;
    }
    return false;
}
bool solve(const Graph&g,int n) {
    if(++nodes>limit){stopped=true;return false;}
    Word targets=bit(n)-1,high=0;
    for(int i=0;i<n;++i){
        const int d=std::popcount(g[i]);
        if((i<defectCount && d>=2) || (cubic && d>=3))targets&=~bit(i);
        if(d>=4)high|=bit(i);
    }
    if(sparseMinimal){
        for(int i=0;i<n;++i) {
            int d=std::popcount(g[i]);
            if(d>=4 && (g[i]&marks)){++dead;return false;}
            if(d>=3 && (g[i]&marks))targets&=~bit(i);
            if(d>=4 && (g[i]&high)){++dead;return false;}
            if(d>=3 && (g[i]&high))targets&=~bit(i);
        }
    }
#ifdef W402_MEMO
    if((!highRoot || std::popcount(g[defectCount])>=4) && memo::seen(g,n,marks))return false;
#endif
    std::array<int,21> a{},b{};
    if(distanceBound){a=distances(g,0);b=distances(g,1);if(a[1]<distanceBound){++dead;return false;}}
    int best=99,pivot=-1;Word options=0;
    for(int i=0;i<n;++i){
        int missing=need(i)-std::popcount(g[i]);if(missing<=0)continue;
        Word poss=available(g,i,targets);
        if(distanceBound)for(Word s=poss;s;s&=s-1){
            int j=std::countr_zero(s);
            if(std::min(a[i]+b[j],a[j]+b[i])+1<distanceBound)poss&=~bit(j);
        }
        int slack=std::popcount(poss)+bound-n-missing;
        if(slack<0){++dead;return false;}
        if(slack<best){best=slack;pivot=i;options=poss;}
    }
    if(pivot<0){witness=g;witnessN=n;return true;}
    return add_options(g,n,pivot,options,need(pivot)-std::popcount(g[pivot]));
}
int main(int argc,char**argv){
    if(argc!=6 && argc!=7)return 2;
    bound=std::stoi(argv[1]);limit=std::stoull(argv[2]);
    defectCount=std::stoi(argv[3]);int mode=std::stoi(argv[4]);cubic=mode==1;highRoot=mode==0;sparseMinimal=std::stoi(argv[5])!=0;
    if(bound<3 || bound>21 || defectCount<0 || defectCount>2 || limit==0)return 2;
    distanceBound=argc==7?std::stoi(argv[6]):0;
    if(distanceBound && (defectCount!=2 || highRoot || distanceBound<1 || distanceBound>=bound))return 2;
    int initial=highRoot?defectCount+1:std::max(defectCount,1);
    Graph start{};
    if(distanceBound){
        initial=distanceBound+1;
        int prev=0;
        for(int i=2;i<initial;++i){add(start,prev,i);prev=i;}
        add(start,prev,1);
    }
    marks=bit(defectCount)-1;
    bool found=solve(start,initial);
    std::cout<<"{\"bound\":"<<bound<<",\"defects\":"<<defectCount<<",\"subcubic\":"<<cubic
      <<",\"high_root\":"<<highRoot<<",\"distance\":"<<distanceBound<<",\"minimal\":"<<sparseMinimal<<",\"states\":"<<nodes<<",\"dead\":"<<dead
      <<",\"status\":\""<<(found?"counterexample":stopped?"incomplete":"exhausted")<<"\""
#ifdef W402_MEMO
      <<",\"representatives\":"<<memo::items.size()<<",\"iso_hits\":"<<memo::hits
#endif
      <<",\"adjacency\":[";
    if(found)for(int i=0;i<witnessN;++i)std::cout<<(i?",":"")<<witness[i];
    std::cout<<"]}\n";
}
