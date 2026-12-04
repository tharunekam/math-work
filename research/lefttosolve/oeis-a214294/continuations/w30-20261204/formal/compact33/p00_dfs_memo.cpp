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
#include <climits>
#include <limits>
#include <stdexcept>
#include <sstream>
#include <cstring>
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

using Bits=array<uint64_t,18>;
Bits occupiedBits[2];
uint64_t positionHash[2]={}, saltOccupy[A], saltHole[A];
array<vector<int>,A> belongs;
vector<vector<int>> cuts;
vector<int> openCut,hitCut,cutRegion;
array<int,A> priority;
array<uint64_t,2> openCorner[2];
vector<array<uint64_t,2>> cutMask;
array<int,A> cornerIndex;
void toggleCorner(int p) {if(region[p]>=0&&cornerIndex[p]>=0){int q=cornerIndex[p];openCorner[region[p]][q/64]^=uint64_t(1)<<(q%64);}}
uint64_t memoHits=0,halfturnHits=0,memoWrites=0,memoEvictions=0,cutDead=0,cutBound=0,forcedCut=0,cutValidationNodes=0;
array<int,2> remainingMin{};
struct State {
    Bits cells{};
    array<uint16_t,10> holes{};
    uint8_t ne=0,sw=0;
    bool operator==(const State& o) const {return cells==o.cells && holes==o.holes && ne==o.ne && sw==o.sw;}
};
struct Entry {State state{}; uint64_t hash=0; uint32_t proof=0; uint8_t view=0;};
constexpr unsigned BUCKETS=(1u<<18),WAYS=4;
vector<Entry> memo;
array<uint8_t,BUCKETS> hand{};
uint64_t mix64(uint64_t x) {
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
void toggle(int p,bool holeSalt) {
    auto& salts=holeSalt?saltHole:saltOccupy;
    for(int d=0;d<2;++d) {
        int q=d?A-1-p:p;
        positionHash[d]^=salts[q];
        if(!holeSalt) occupiedBits[d][q/64]^=uint64_t(1)<<(q%64);
    }
}
State stateView(int d) {
    State k; k.cells=occupiedBits[d]; k.holes.fill(UINT16_MAX);
    for(size_t i=0;i<chosenHole.size();++i) k.holes[i]=d?A-1-chosenHole[i]:chosenHole[i];
    sort(k.holes.begin(),k.holes.begin()+chosenHole.size());
    k.ne=holes[d]; k.sw=holes[1-d]; return k;
}
int canonicalView() {
    if(positionHash[0]!=positionHash[1]) return positionHash[1]<positionHash[0];
    auto x=stateView(0),y=stateView(1);
    if(x.cells!=y.cells)return y.cells<x.cells;
    return y.holes<x.holes;
}
int lookup(uint64_t key,int view) {
    auto b=(key&(BUCKETS-1))*WAYS;
    for(unsigned j=0;j<WAYS;++j) {
        const Entry& e=memo[b+j];
        if(e.proof && e.hash==key && e.state==stateView(view)) {
            ++memoHits;halfturnHits+=e.view!=view;return e.proof-1;
        }
    }
    return -1;
}
void remember(uint64_t key,int view,uint32_t proof) {
    auto bucket=key&(BUCKETS-1);
    auto b=bucket*WAYS;
    unsigned j=0;
    while(j<WAYS && memo[b+j].proof) ++j;
    if(j==WAYS){j=hand[bucket]++%WAYS;++memoEvictions;}
    memo[b+j]={stateView(view),key,proof+1,uint8_t(view)};
    ++memoWrites;
}

void install() {
    int tid=0;
    for (int r=0;r<31;++r) for (int c=0;c<31;++c)
    for (int a=0;a<2;++a) for (int b=0;b<2;++b,++tid) {
        int v=0;
        for (int u=0;u<3;++u) for(int w=0;w<3;++w)
            if(u==2*a||w==2*b) {int p=(r+u)*N+c+w; tiles[tid][v++]=p; touching[p].push_back(tid);}
        assert(v==5);
    }
    assert(tid==T); live.fill(true); mark.fill(0); memo.resize(size_t(BUCKETS)*WAYS);
    for(int p=0;p<A;++p) {
        int r=p/N,c=p%N;
        region[p]=(r<16&&c>16)?0:((r>16&&c<16)?1:-1);
        covers[p]=int(touching[p].size());saltOccupy[p]=mix64(2*p);saltHole[p]=mix64(2*p+1);
        // Give the rigid NW/SE quadrants their own decision phase. Forced moves remain global.
        int phase=r<16&&c<16?0:(r>16&&c>16?1:2);
        priority[p]=phase*A+p;
        int rr=min(r,32-r),cc=min(c,32-c);cornerIndex[p]=(rr<9&&cc<9)?rr*9+cc:-1;toggleCorner(p);
    }
}
void occupy(int p) {
    assert(!mark[p]); mark[p]=1; --freeCount;toggle(p,false);toggleCorner(p);for(int j:belongs[p]) --openCut[j];
    for(int t:touching[p]) if(live[t]) {
        live[t]=false; disabled.push_back(t);
        for(int q:tiles[t]) --covers[q];
    }
}
void restore(int p) {assert(mark[p]); mark[p]=0; ++freeCount;toggle(p,false);toggleCorner(p);for(int j:belongs[p]) ++openCut[j];}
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

bool canCoverMask(const vector<int>& target) {
    ++cutValidationNodes;
    int best=-1,nopt=INT_MAX;
    for(int p:target) if(!mark[p] && covers[p]<nopt){best=p;nopt=covers[p];}
    if(best<0)return true;
    for(int t:touching[best]) if(live[t]) {
        size_t old=disabled.size();for(int p:tiles[t])occupy(p);
        bool possible=canCoverMask(target);
        for(int p:tiles[t])restore(p);enableAfter(old);
        if(possible)return true;
    }
    return false;
}
void readAndVerifyMasks() {
    int n=0;if(!(cin>>n)||n!=33)throw runtime_error("expected 33 native source masks");
    vector<vector<int>> checked;
    for(int i=0;i<n;++i) {
        int k=0;if(!(cin>>k)||k<1||k>81)throw runtime_error("invalid source mask size");
        vector<int> original(k);
        for(int &q:original) {
            if(!(cin>>q)||q<0||q/N>8||q%N>8)throw runtime_error("invalid native mask cell");
        }
        sort(original.begin(),original.end());
        if(adjacent_find(original.begin(),original.end())!=original.end())throw runtime_error("duplicate cell");
        for(int v=0;v<4;++v){
            vector<int> reflected;
            for(int q:original){int r=q/N,c=q%N;reflected.push_back((v&2?32-r:r)*N+(v&1?32-c:c));}
            if(canCoverMask(reflected))throw runtime_error("physical mask has a counterexample");
            checked.push_back(reflected);
        }
    }
    if(freeCount!=A||!disabled.empty())throw runtime_error("cut validation did not restore state");
    for(auto &mask:checked) {
        int j=cuts.size();cuts.push_back(mask);openCut.push_back(mask.size());hitCut.push_back(0);
        cutRegion.push_back(region[mask.front()]);
        array<uint64_t,2> bits{};for(int p:mask){int q=cornerIndex[p];assert(q>=0);bits[q/64]|=uint64_t(1)<<(q%64);}cutMask.push_back(bits);
        for(int p:mask){if(region[p]!=cutRegion[j])throw runtime_error("mixed hole regions");belongs[p].push_back(j);}
    }
}
void holeTag(int p,int delta,bool extra) {
    for(int j:belongs[p])hitCut[j]+=delta;
    if(extra)toggle(p,true);
}
int inspectCuts(int &forcedPoint) {
    // Each unhit cut needs a future hole. Greedily chosen pairwise disjoint
    // open candidate sets require distinct holes in their quadrant.
    array<uint64_t,2> used[2]{};
    int need[2]={};
    for(size_t i=0;i<cuts.size();++i) if(!hitCut[i]) {
        int g=cutRegion[i];
        if(g<0||holes[g]==5||!openCut[i])return 3;
        array<uint64_t,2> bits={cutMask[i][0]&openCorner[g][0],cutMask[i][1]&openCorner[g][1]};
        if(openCut[i]==1 && forcedPoint<0) {
            int q=bits[0]?__builtin_ctzll(bits[0]):64+__builtin_ctzll(bits[1]);
            forcedPoint=g==0?(q/9)*N+32-q%9:(32-q/9)*N+q%9;
            assert(!mark[forcedPoint] && region[forcedPoint]==g);
        }
        if(!(bits[0]&used[g][0]) && !(bits[1]&used[g][1])) {
            used[g][0]|=bits[0];used[g][1]|=bits[1];++need[g];
        }
    }
    remainingMin={need[0],need[1]};
    if(need[0]>5-holes[0]||need[1]>5-holes[1])return 4;
    int low=need[0]+need[1],room=10-holes[0]-holes[1];
    if(low+(freeCount-low%5+5)%5>room)return 4;
    return 0;
}

Result visit(int depth) {
    if(nodes>=budget)return Open;
    if((nodes&255)==0 && chrono::duration<double>(Clock::now()-searchStart).count()>=limitSec)return Open;
    uint32_t id=nodes++;maxDepth=max(depth,maxDepth);
    if(freeCount==0){++solved;return Sat;}
    if(freeCount%5>10-holes[0]-holes[1]){++deadArea;preorder.push_back(1);return Unsat;}
    int view=canonicalView();uint64_t h=positionHash[view];
    int prior=lookup(h,view);
    if(prior>=0){
        preorder.push_back(5);
        unsigned k=prior;do{unsigned char b=k&127;k>>=7;preorder.push_back(b|(k?128:0));}while(k);
        return Unsat;
    }
    int forcedPoint=-1,reason=inspectCuts(forcedPoint);
    if(reason){if(reason==3)++cutDead;else ++cutBound;preorder.push_back(reason);return Unsat;}
    int best=-1,choices=99,rank=INT_MAX;
    for(int p=0;p<A;++p)if(!mark[p]) {
        int score=covers[p]+int(holeAllowed(p));int phase=priority[p]/A;
        int r=score<=1?score:2+phase*32+score;
        if(r<rank){best=p;choices=score;rank=r;if(score==0)break;}
    }
    assert(best>=0);
    if(!choices){++deadCell;preorder.push_back(0);return Unsat;}
    bool byCut=forcedPoint>=0;
    if(byCut){best=forcedPoint;choices=1;assert(holeAllowed(best));}
    if(choices>1&&componentImpossible()){++deadComponents;preorder.push_back(2);return Unsat;}
    if(choices==1)++forced;else ++branches;++opts.at(choices);
    if(byCut){preorder.push_back(6);++forcedCut;}else preorder.push_back(16+choices);
    int seen=0;
    if(!byCut)for(int t:touching[best])if(live[t]){
        size_t old=disabled.size();for(int p:tiles[t])occupy(p);selected.push_back(t);
        Result r=visit(depth+1);if(r!=Unsat)return r;
        selected.pop_back();for(int p:tiles[t])restore(p);enableAfter(old);++seen;
        if(!depth)++finishedRootOptions;
    }
    if(holeAllowed(best)) {
        size_t old=disabled.size();occupy(best);++holes[region[best]];holeTag(best,1,true);chosenHole.push_back(best);
        Result r=visit(depth+1);if(r!=Unsat)return r;
        chosenHole.pop_back();holeTag(best,-1,true);--holes[region[best]];restore(best);enableAfter(old);++seen;
        if(!depth)++finishedRootOptions;
    }
    assert(seen==choices);
    if(choices>1)remember(h,view,id);
    return Unsat;
}
int main(int argc,char**argv) {
    budget=argc>1?stoull(argv[1]):50000000;limitSec=argc>2?stoi(argv[2]):120;
    if(budget>50000000||limitSec>120||budget==0||limitSec<=0)return 2;
    auto initial=Clock::now();install();readAndVerifyMasks();
    double cutTime=chrono::duration<double>(Clock::now()-initial).count();
    for(int p:{2*33+3,3*33,30*33+29,29*33+32}){assert(region[p]==-1);occupy(p);holeTag(p,1,false);}
    preorder.reserve(2*budget);
    searchStart=Clock::now();auto r=visit(0);
    cerr<<"{\"result\":\""<<(r==Open?"UNKNOWN":r==Sat?"SAT":"EXHAUSTED_UNSAT")<<"\",\"states\":"<<nodes<<",\"node_cap\":"<<budget
        <<",\"search_time_cap\":"<<limitSec<<",\"search_seconds\":"<<chrono::duration<double>(Clock::now()-searchStart).count()
        <<",\"cut_count\":"<<cuts.size()<<",\"cut_verification_nodes\":"<<cutValidationNodes<<",\"cut_verification_seconds\":"<<cutTime
        <<",\"memo_entries\":"<<memo.size()<<",\"memo_bytes\":"<<memo.size()*sizeof(Entry)<<",\"memo_hits\":"<<memoHits
        <<",\"halfturn_hits\":"<<halfturnHits<<",\"memo_writes\":"<<memoWrites<<",\"memo_evictions\":"<<memoEvictions
        <<",\"branch_states\":"<<branches<<",\"forced_states\":"<<forced<<",\"forced_by_cut\":"<<forcedCut
        <<",\"dead_no_cell_option\":"<<deadCell<<",\"dead_area\":"<<deadArea<<",\"dead_component\":"<<deadComponents
        <<",\"dead_no_possible_cut_hole\":"<<cutDead<<",\"dead_lower_bound\":"<<cutBound
        <<",\"max_depth\":"<<maxDepth<<",\"completed_root_choices\":"<<finishedRootOptions<<",\"preorder_prefix_bytes\":"<<preorder.size()
        <<",\"frontier_tile_ids\":[";for(size_t i=0;i<selected.size();++i){if(i)cerr<<',';cerr<<selected[i]+1;}
    cerr<<"],\"frontier_extra_holes\":[";for(size_t i=0;i<chosenHole.size();++i){if(i)cerr<<',';cerr<<chosenHole[i];}
    cerr<<"]}\n";if(r==Unsat)cout.write((const char*)preorder.data(),preorder.size());
}
