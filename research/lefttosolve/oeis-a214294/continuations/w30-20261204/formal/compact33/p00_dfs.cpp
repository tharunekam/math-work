// Deterministic geometric exact-cover search for the q2552/p00 side-33 case.
// Every unassigned cell must be covered by exactly one compatible incident V
// or taken as a hole in one of the two 5-hole quadrants.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <queue>
#include <string>
#include <vector>
using namespace std;
constexpr int N=33, A=N*N, T=31*31*4;
using Clock=chrono::steady_clock;
array<array<int,5>,T> tiles;
array<vector<int>,A> touching;
array<int,A> region, covers, mark;
array<bool,T> live;
int holes[2]={}, freeCount=A;
vector<int> disabled;
vector<int> selected, chosenHole;
vector<unsigned char> preorder;
uint64_t nodes=0,branches=0,forced=0,deadCell=0,deadArea=0,deadComponents=0,solved=0,finishedRootOptions=0,budget=1000000;
array<uint64_t,32> opts{};
int maxDepth=0,limitSec=120;
Clock::time_point searchStart;
enum Result {Unsat,Sat,Open};
void install() {
    int tid=0;
    for (int r=0;r<31;++r) for (int c=0;c<31;++c)
    for (int a=0;a<2;++a) for (int b=0;b<2;++b,++tid) {
        int v=0;
        for (int u=0;u<3;++u) for(int w=0;w<3;++w)
            if(u==2*a||w==2*b) {int p=(r+u)*N+c+w; tiles[tid][v++]=p; touching[p].push_back(tid);}
        assert(v==5);
    }
    assert(tid==T); live.fill(true); mark.fill(0);
    for(int p=0;p<A;++p) {
        int r=p/N,c=p%N;
        region[p]=(r<16&&c>16)?0:((r>16&&c<16)?1:-1);
        covers[p]=int(touching[p].size());
    }
}
void occupy(int p) {
    assert(!mark[p]); mark[p]=1; --freeCount;
    for(int t:touching[p]) if(live[t]) {
        live[t]=false; disabled.push_back(t);
        for(int q:tiles[t]) --covers[q];
    }
}
void restore(int p) {assert(mark[p]); mark[p]=0; ++freeCount;}
void enableAfter(size_t old) {
    while(disabled.size()>old) {
        int t=disabled.back(); disabled.pop_back();
        assert(!live[t]); live[t]=true; for(int q:tiles[t]) ++covers[q];
    }
}
bool holeAllowed(int p) {return region[p]>=0&&holes[region[p]]<5;}
bool componentImpossible() {
    array<unsigned char,A> seen{};
    array<int,A> todo;
    int total=0,requireNE=0,requireSW=0;
    for(int first=0;first<A;++first) if(!mark[first]&&!seen[first]) {
        int head=0,tail=0,reg[2]={};
        auto put=[&](int q){if(!mark[q]&&!seen[q]) {seen[q]=1;todo[tail++]=q;}};
        put(first);
        while(head<tail) {
            int p=todo[head++];
            if(region[p]>=0) ++reg[region[p]];
            if(p>=N) put(p-N);
            if(p<A-N) put(p+N);
            if(p%N) put(p-1);
            if(p%N+1<N) put(p+1);
        }
        int mod=tail%5;
        int e=min(reg[0],5-holes[0]),w=min(reg[1],5-holes[1]);
        if(mod>e+w) return true;
        total+=mod;requireNE+=max(0,mod-w);requireSW+=max(0,mod-e);
        if(total>10-holes[0]-holes[1]||requireNE>5-holes[0]||requireSW>5-holes[1]) return true;
    }
    return false;
}
Result visit(int depth) {
    if(nodes>=budget) return Open;
    if((nodes&127)==0&&chrono::duration<double>(Clock::now()-searchStart).count()>=limitSec) return Open;
    ++nodes; maxDepth=max(depth,maxDepth);
    if(freeCount==0) {++solved; return Sat;}
    if(freeCount%5>10-holes[0]-holes[1]) {++deadArea;preorder.push_back(1);return Unsat;}
    int best=-1, choices=100;
    for(int p=0;p<A;++p) if(!mark[p]) {
        int score=covers[p]+int(holeAllowed(p));
        if(score<choices) {best=p;choices=score;if(!score)break;}
    }
    assert(best>=0);
    if(choices==0) {++deadCell;preorder.push_back(0);return Unsat;}
    if(choices>1 && componentImpossible()) {++deadComponents;preorder.push_back(2);return Unsat;}
    choices==1?++forced:++branches; ++opts.at(choices);
    preorder.push_back(16+choices);
    int enumerated=0;
    for(int t:touching[best]) if(live[t]) {
        size_t old=disabled.size();
        for(int q:tiles[t]) occupy(q);
        selected.push_back(t);
        Result res=visit(depth+1);
        if(res!=Unsat) return res;
        selected.pop_back();
        for(int q:tiles[t]) restore(q);
        enableAfter(old);++enumerated;
        if(depth==0) ++finishedRootOptions;
    }
    if(holeAllowed(best)) {
        size_t old=disabled.size();
        occupy(best);++holes[region[best]];chosenHole.push_back(best);
        Result res=visit(depth+1);
        if(res!=Unsat) return res;
        chosenHole.pop_back();--holes[region[best]];restore(best);enableAfter(old);
        ++enumerated;if(depth==0) ++finishedRootOptions;
    }
    assert(choices==enumerated);
    return Unsat;
}
int main(int argc,char**argv) {
    if(argc>1) budget=stoull(argv[1]); if(argc>2) limitSec=stoi(argv[2]);
    install();
    for(int p:{2*33+3,3*33,30*33+29,29*33+32}) {assert(region[p]==-1);occupy(p);}
    searchStart=Clock::now();auto r=visit(0);
    cerr<<"{\"result\":\""<<(r==Open?"UNKNOWN":r==Sat?"SAT":"EXHAUSTED_UNSAT")<<"\",\"nodes\":"<<nodes
        <<",\"budget\":"<<budget<<",\"time_limit\":"<<limitSec<<",\"elapsed\":"<<chrono::duration<double>(Clock::now()-searchStart).count()
        <<",\"branch_states\":"<<branches<<",\"forced_states\":"<<forced<<",\"dead_no_cell_option\":"<<deadCell
        <<",\"dead_area\":"<<deadArea<<",\"dead_component\":"<<deadComponents<<",\"max_depth\":"<<maxDepth
        <<",\"finished_root_options\":"<<finishedRootOptions<<",\"preorder_bytes\":"<<preorder.size()<<",\"histogram\":[";
    for(int i=0;i<(int)opts.size();++i) {if(i)cerr<<',';cerr<<opts[i];}
    cerr<<"],\"frontier_tile_ids\":["; for(size_t i=0;i<selected.size();++i){if(i)cerr<<',';cerr<<selected[i]+1;}
    cerr<<"],\"frontier_extra_holes\":[";for(size_t i=0;i<chosenHole.size();++i){if(i)cerr<<',';cerr<<chosenHole[i];}
    cerr<<"]}\n";
    if(r==Unsat) cout.write((const char*)preorder.data(),preorder.size());
}