// Build: c++ -std=c++17 -O3 q6_dense_merge.cpp -o q6_dense_merge
// Modes: default empty-face test at 132, --unrestricted-133, --enumerate-132,
// --count-131 (labelled census plus one-axis repair diagnostics), or
// --enumerate-empty-131 (the same receipt and empty-only raw triples).
// Enumeration writes three hex masks per line to stdout and its receipt to stderr.
// Test: ./q6_dense_merge --self-test
// Input: one complete Q5 orbit catalogue, each line "size hexmask orbitSize".
// Edge bits are axis-major, then increasing lower endpoint (omit the own bit).
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using EdgeMask = unsigned __int128;
using Neighbors = std::array<uint16_t,16>;
using Profile = std::array<int,5>;
using std::vector;

static void check(bool ok, const char *msg) { if (!ok) throw std::runtime_error(msg); }
static int pop(unsigned x) { return __builtin_popcount(x); }
static int low(unsigned x) { return __builtin_ctz(x); }
static EdgeMask edgeBit(int e) { return EdgeMask(1)<<e; }
static int edgeId(int v, int i) {
    return 16*i + ((v & ((1<<i)-1)) | ((v>>(i+1))<<i));
}
static int endpoint(int e) {
    int i=e/16, k=e%16;
    return (k & ((1<<i)-1)) | ((k>>i)<<(i+1));
}
static std::string hex(EdgeMask x) {
    std::string s(20,'0');
    for (int i=19;i>=0;--i) { s[i]="0123456789abcdef"[x&15]; x>>=4; }
    return s;
}
static EdgeMask parseHex(std::string s) {
    if (s.rfind("0x",0)==0 || s.rfind("0X",0)==0) s=s.substr(2);
    check(!s.empty() && s.size()<=20,"invalid Q5 hex length");
    EdgeMask x=0;
    for (char c:s) {
        int k=(c>='0' && c<='9')?c-'0':(c>='a' && c<='f')?c-'a'+10:
              (c>='A' && c<='F')?c-'A'+10:-1;
        check(k>=0,"invalid hex digit"); x=(x<<4)|k;
    }
    return x;
}
static Profile profile(EdgeMask x) {
    Profile p{};
    for (int i=0;i<5;++i) p[i]=pop(uint16_t(x>>(16*i)));
    return p;
}
static Neighbors adjacent(EdgeMask x) {
    Neighbors a{};
    for (int e=0;e<80;++e) if (x&edgeBit(e)) {
        int u=endpoint(e), v=u^(1<<(e/16));
        if (__builtin_parity(unsigned(u))) std::swap(u,v);
        a[u>>1] |= uint16_t(1u<<(v>>1));
    }
    return a;
}
static uint32_t sideBits(unsigned rows,int parity) {
    uint32_t out=0;
    for (;rows;rows&=rows-1) {
        unsigned i=low(rows),v=(i<<1)|(__builtin_parity(i)^parity);
        out|=uint32_t(1)<<v;
    }
    return out;
}
static vector<EdgeMask> faces() {
    vector<EdgeMask> result;
    for (int i=0;i<5;++i) for (int j=i+1;j<5;++j)
        for (int v=0;v<32;++v) if (!(v&((1<<i)|(1<<j))))
            result.push_back(edgeBit(edgeId(v,i))|edgeBit(edgeId(v^(1<<j),i))|
                             edgeBit(edgeId(v,j))|edgeBit(edgeId(v^(1<<i),j)));
    return result;
}

// Find an independent set of at least 'need' after deleting banned vertices.
// A greedy matching frequently rules out the pair before augmentation.
// In the surviving bipartite graph, alternating reachability returns a
// maximum independent set by the matching/cover duality. Full masks remain
// in Q5 vertex order, while the matching uses two 16-vertex parity classes.
static bool independent(const Neighbors &adj, unsigned left, unsigned right,
                        int need,uint32_t &witness) {
    int budget=pop(left)+pop(right)-need;
    if (budget<0) return false;
    std::array<int,16> owner; owner.fill(-1);
    unsigned unmatched=left,freeRight=right;
    int count=0;
    for (unsigned todo=left;todo;todo&=todo-1) {
        int u=low(todo);
        unsigned avail=adj[u]&freeRight;
        if (avail) {
            int v=low(avail);
            owner[v]=u; freeRight^=1u<<v; unmatched^=1u<<u;
            if (++count>budget) return false;
        }
    }
    auto augment=[&](auto&& self,int u,unsigned &seen)->bool {
        unsigned options=adj[u]&right&~seen;
        while (options) {
            int v=low(options); seen|=1u<<v;
            if (owner[v]<0 || self(self,owner[v],seen)) {
                owner[v]=u;return true;
            }
            options &= ~seen;
        }
        return false;
    };
    for (unsigned todo=unmatched;todo;todo&=todo-1) {
        int u=low(todo);
        unsigned seen=0;
        if (augment(augment,u,seen)) {
            unmatched^=1u<<u;
            if (++count>budget) return false;
        }
    }
    unsigned reachedLeft=unmatched,reachedRight=0,front=unmatched;
    while (front) {
        unsigned next=0;
        for (;front;front&=front-1) next|=adj[low(front)];
        next&=right&~reachedRight; reachedRight|=next;
        for (;next;next&=next-1) {
            int u=owner[low(next)];
            check(u>=0,"unmatched right vertex reached after maximum matching");
            if (!(reachedLeft&(1u<<u))) { reachedLeft|=1u<<u; front|=1u<<u; }
        }
    }
    witness=sideBits(reachedLeft,0)|sideBits(right&~reachedRight,1);
    check(pop(witness)==pop(left)+pop(right)-count,"matching certificate size mismatch");
    return true;
}

struct Geometry {
    vector<std::array<uint8_t,80>> permutations;
    std::array<std::array<uint16_t,65536>,16> translated{};
    Geometry() {
        std::array<int,5> p{0,1,2,3,4};
        do {
            std::array<uint8_t,80> row{};
            for (int e=0;e<80;++e) {
                int x=endpoint(e),y=0;
                for (int i=0;i<5;++i) if (x&(1<<i)) y|=1<<p[i];
                row[e]=edgeId(y,p[e/16]);
            }
            permutations.push_back(row);
        } while (std::next_permutation(p.begin(),p.end()));
        for (int t=0;t<16;++t) for (unsigned x=1;x<65536;++x)
            translated[t][x]=translated[t][x&(x-1)] | uint16_t(1u<<(low(x)^t));
    }
    vector<EdgeMask> orbit(EdgeMask x) const {
        vector<EdgeMask> all; all.reserve(3840);
        for (auto &p:permutations) {
            EdgeMask y=0;
            for (int e=0;e<80;++e) if (x&edgeBit(e)) y|=edgeBit(p[e]);
            for (int t=0;t<32;++t) {
                EdgeMask z=0;
                for (int i=0;i<5;++i)
                    z|=EdgeMask(translated[edgeId(t,i)%16][uint16_t(y>>(16*i))])<<(16*i);
                all.push_back(z);
            }
        }
        std::sort(all.begin(),all.end());
        all.erase(std::unique(all.begin(),all.end()),all.end()); return all;
    }
};
struct Rep {
    int size,orbitSize,index;
    EdgeMask mask;
    Profile counts;
    Neighbors adj;
    int empty;
};
struct Stats {
    uint64_t placements=0,feasible=0,facetCandidates=0,transverseTests=0,rungSets=0;
    uint64_t rawEmpty=0,rawFacetEmpty=0,scaledExtensions=0;
    std::map<int,std::array<uint64_t,3>> weighted;
};
using OutputRow=std::tuple<EdgeMask,EdgeMask,uint32_t>;
static bool directCheck(EdgeMask a,EdgeMask b,uint32_t rungs,int required) {
    auto square=faces(); bool empty=false;
    for (EdgeMask m:{a,b}) for (EdgeMask f:square) {
        check((m&f)!=f,"witness fills a facet square");
        empty|=!(m&f);
    }
    for (int e=0;e<80;++e) {
        int u=endpoint(e),v=u^(1<<(e/16));
        int c=int(bool(a&edgeBit(e)))+int(bool(b&edgeBit(e)))+
            ((rungs>>u)&1u)+((rungs>>v)&1u);
        check(c<4,"witness fills a transverse square"); empty|=(c==0);
    }
    check(pop(rungs)==required,"wrong witness rung count"); return empty;
}
static void printWitness(const char *label,EdgeMask a,EdgeMask b,uint32_t rungs,int target,
                         std::ostream &out=std::cout) {
    out<<label<<" lower="<<hex(a)<<" upper="<<hex(b)
             <<" rungs="<<std::hex<<std::setfill('0')<<std::setw(8)<<rungs
             <<std::setfill(' ')<<std::dec<<" edges="<<target<<'\n';
}
// Independent sets split uniquely into even and odd subsets. Try every
// even subset, then enumerate exactly the needed number of non-neighboring
// odd vertices. This also works if a feasible overlay has surplus rungs.
template<class Visit>
static void allRungs(const Neighbors &adj,int r,const Visit &visit) {
    auto scan=[&](auto&& self,int left,unsigned chosen,unsigned allowed,int need)->void {
        if (need<0 || need>16-left+pop(allowed)) return;
        if (left<16) {
            self(self,left+1,chosen,allowed,need);
            self(self,left+1,chosen|(1u<<left),allowed&~adj[left],need-1);
            return;
        }
        uint32_t even=sideBits(chosen,0);
        auto choose=[&](auto&& self,unsigned remaining,int k,unsigned picked)->void {
            int available=pop(remaining);
            if (k==0 || k==available) {
                if (k) picked|=remaining;
                visit(even|sideBits(picked,1));
                return;
            }
            unsigned first=remaining&-remaining;
            self(self,remaining^first,k-1,picked|first);
            self(self,remaining^first,k,picked);
        };
        choose(choose,allowed,need,0);
    };
    scan(scan,0,0,65535,r);
}

// For each possible Q6 split and each Q5 site edge, identify its two
// parallel horizontal edges in the Q6 directional masks.
struct Crossing { int axis,left,right; uint32_t lo,hi,evenSite,oddSite; };
static auto crossings() {
    std::array<std::array<Crossing,80>,6> table{};
    auto omit=[](int v,int i){return (v&((1<<i)-1))|((v>>(i+1))<<i);};
    for (int split=0;split<6;++split) for (int e=0;e<80;++e) {
        int j=e/16,u=endpoint(e),v=u^(1<<j),a=j+(j>=split);
        int x=(u&((1<<split)-1))|((u>>split)<<(split+1));
        if (__builtin_parity(unsigned(u))) std::swap(u,v);
        table[split][e]={a,u>>1,v>>1,uint32_t(1)<<omit(x,a),
            uint32_t(1)<<omit(x^(1<<split),a),uint32_t(1)<<u,uint32_t(1)<<v};
    }
    return table;
}
// Return 0 for a direct addition, 1 for a one-direction replacement only,
// and 2 if no one-direction replacement gains an edge. All six axes are
// tested, irrespective of which least axis was used to enumerate the graph.
static int repairClass(EdgeMask a,EdgeMask b,uint32_t rungs,bool testExchange,int &additions) {
    static const auto table=crossings();
    std::array<uint32_t,6> rows{};
    for (int i=0;i<5;++i)
        rows[i]=uint16_t(a>>(16*i))|(uint32_t(uint16_t(b>>(16*i)))<<16);
    rows[5]=rungs;bool canReplace=false;additions=0;
    for (int split=0;split<6;++split) {
        auto sites=rows[split],blocked=sites;Neighbors overlap{};
        for (const auto &c:table[split])
            if ((rows[c.axis]&c.lo) && (rows[c.axis]&c.hi)) {
                overlap[c.left]|=uint16_t(1u<<c.right);
                if (sites&c.evenSite) blocked|=c.oddSite;
                if (sites&c.oddSite) blocked|=c.evenSite;
            }
        additions+=pop(~blocked);
        uint32_t witness=0;
        if (testExchange && !additions && !canReplace)
            canReplace=independent(overlap,65535,65535,pop(sites)+1,witness);
    }
    return additions ? 0 : canReplace ? 1 : 2;
}
static void countNear(const Rep &a,const Rep &b,EdgeMask upper,const Neighbors &common,
                      int r,Stats &stats,vector<OutputRow> *enumeration) {
    static std::set<std::pair<int,int>> sampled;
    auto p=profile(upper);int minima=1;
    for (int i=0;i<5;++i) minima+=int(p[i]+a.counts[i]==r);
    // 6 choices of split axis, both facet orders when their orbits differ,
    // and every placement of the normalized lower facet. Each labelled
    // graph has exactly 'minima' eligible splits. Scale by lcm(1,...,6).
    uint64_t scaled=uint64_t(360/minima)*a.orbitSize*(a.index==b.index?1:2);
    vector<uint32_t> absent;
    for (int e=0;e<80;++e) if (!((a.mask|upper)&edgeBit(e))) {
        int u=endpoint(e),v=u^(1<<(e/16));
        absent.push_back((uint32_t(1)<<u)|(uint32_t(1)<<v));
    }
    allRungs(common,r,[&](uint32_t sites){
        ++stats.rungSets;
        int empty=a.empty+b.empty;
        for (auto endpoints:absent) empty+=int(!(sites&endpoints));
        int additions=0;
        int kind=repairClass(a.mask,upper,sites,empty>0,additions);
        stats.scaledExtensions+=scaled*additions;
        if (empty) {
            ++stats.rawEmpty;
            stats.rawFacetEmpty+=int(a.empty+b.empty>0);
            if (sampled.emplace(empty,kind).second) {
                check(directCheck(a.mask,upper,sites,r),"empty diagnostic witness mismatch");
                std::ostream &out=enumeration ? std::cerr : std::cout;
                out<<"sample empty="<<empty<<" repair-class="<<kind<<' ';
                printWitness("graph",a.mask,upper,sites,131,out);
            }
            if (enumeration) {
                check(directCheck(a.mask,upper,sites,r),"empty export mismatch");
                enumeration->emplace_back(a.mask,upper,sites);
            }
        }
        stats.weighted[empty][empty ? kind : 0]+=scaled;
    });
}
static bool examine(const Rep &a,const Rep &b,EdgeMask upper,const Neighbors &adjB,
                    int r,int target,bool &printedLowerBound,Stats &stats,
                    vector<OutputRow> *enumeration) {
    ++stats.placements;
    Neighbors common{};
    for (int u=0;u<16;++u) common[u]=a.adj[u]&adjB[u];
    uint32_t rungs=0;
    if (!independent(common,65535,65535,r,rungs)) return false;
    ++stats.feasible;
    if (target==131) {countNear(a,b,upper,common,r,stats,enumeration);return false;}
    if (enumeration) {
        allRungs(common,r,[&](uint32_t sites){
            directCheck(a.mask,upper,sites,r);
            enumeration->emplace_back(a.mask,upper,sites);++stats.rungSets;
        });
        return false;
    }
    uint32_t first=rungs;
    while (pop(first)>r) first&=first-1;
    if (!printedLowerBound) {
        directCheck(a.mask,upper,first,r);
        printWitness("Unrestricted witness",a.mask,upper,first,target);
        printedLowerBound=true;
    }
    if (target==133) return true;
    bool found=a.empty || b.empty;
    if (found) ++stats.facetCandidates;
    for (int e=0;!found && e<80;++e) if (!((a.mask|upper)&edgeBit(e))) {
        int u=endpoint(e),v=u^(1<<(e/16));
        if (__builtin_parity(unsigned(u))) std::swap(u,v);
        ++stats.transverseTests;
        found=independent(common,65535^(1u<<(u>>1)),65535^(1u<<(v>>1)),r,rungs);
    }
    if (found) {
        while (pop(rungs)>r) rungs&=rungs-1;
        check(directCheck(a.mask,upper,rungs,r),"claimed empty face absent");
        printWitness("Empty-face witness",a.mask,upper,rungs,target);
    }
    return found;
}
static void selfTest() {
    vector<int> ids;
    for (int i=0;i<3;++i) for (int v=0;v<8;++v) if (!(v&(1<<i))) ids.push_back(edgeId(v,i));
    // Exhaust every Q3 graph and every possible empty transverse face.
    for (int m=0;m<4096;++m) {
        EdgeMask edges=0;
        for (int j=0;j<12;++j) if (m&(1<<j)) edges|=edgeBit(ids[j]);
        auto adj=adjacent(edges);
        for (int ban=-1;ban<12;++ban) {
            unsigned banned=0,L=15,R=15;
            if (ban>=0) {
                int u=endpoint(ids[ban]),v=u^(1<<(ids[ban]/16));
                banned=(1u<<u)|(1u<<v);
                if (__builtin_parity(unsigned(u))) std::swap(u,v);
                L^=1u<<(u>>1); R^=1u<<(v>>1);
            }
            int best=0;
            for (unsigned s=0;s<256;++s) if (!(s&banned) && pop(s)>best) {
                bool legal=true;
                for (int j=0;j<12;++j) if (m&(1<<j)) {
                    int u=endpoint(ids[j]),v=u^(1<<(ids[j]/16));
                    if (((s>>u)&(s>>v)&1u)!=0) { legal=false;break; }
                }
                if (legal) best=pop(s);
            }
            uint32_t witness=0;
            check(independent(adj,L,R,best,witness) && pop(witness)==best &&
                  !(witness&banned),"Q3 optimum mismatch");
            check(!independent(adj,L,R,best+1,witness),"Q3 cutoff mismatch");
            for (int j=0;j<12;++j) if (m&(1<<j)) {
                int u=endpoint(ids[j]),v=u^(1<<(ids[j]/16));
                check(!((witness>>u)&(witness>>v)&1u),"Q3 witness not independent");
            }
        }
    }
    std::cout<<"Q3 matching, deleted endpoints and witnesses: 4096 x 13 cases passed\n";
}
int main(int argc,char **argv) {
    try {
        if (argc==2 && std::string(argv[1])=="--self-test") { selfTest();return 0; }
        const std::string mode=argc==3 ? argv[2] : "";
        const bool countNearMode=mode=="--count-131" || mode=="--enumerate-empty-131";
        check(argc==2 || (argc==3 && (mode=="--unrestricted-133" ||
                                     mode=="--enumerate-132" || countNearMode)),
              "usage: q6_dense_merge Q5_CATALOGUE [--unrestricted-133 | --enumerate-132 | --count-131 | --enumerate-empty-131] | --self-test");
        const int target=mode=="--unrestricted-133" ? 133 : countNearMode ? 131 : 132;
        const bool enumerate=mode=="--enumerate-132" || mode=="--enumerate-empty-131";
        std::ostream &receipt=enumerate ? std::cerr : std::cout;
        std::ifstream in(argv[1]); check(bool(in),"cannot open Q5 catalogue");
        vector<Rep> reps; auto squares=faces();
        std::map<int,std::map<Profile,vector<int>>> groups;
        std::map<int,uint64_t> sizes,labels;
        std::string line;
        while (std::getline(in,line)) {
            auto pos=line.find('#'); if (pos!=std::string::npos) line.erase(pos);
            std::istringstream input(line); input>>std::ws; if (input.eof()) continue;
            int s,orb;std::string mask,extra;
            check(bool(input>>s>>mask>>orb) && !(input>>extra),"invalid catalogue row");
            check(s>=54 && s<=56 && orb>0 && 3840%orb==0,"invalid size or orbit");
            EdgeMask x=parseHex(mask);Profile p=profile(x);int n=0;
            for (int v:p) n+=v;
            check(n==s,"catalogue edge count mismatch"); int empty=0;
            for (EdgeMask face:squares) {check((x&face)!=face,"input fills a square");empty+=int(!(x&face));}
            int i=int(reps.size());
            reps.push_back({s,orb,i,x,p,adjacent(x),empty});groups[s][p].push_back(i);
            ++sizes[s];labels[s]+=orb;
        }
        // These independently reproducible catalogue totals guard against a
        // truncated input. Distinctness and actual orbit sizes are checked
        // below by applying each of the 32 * 5! symmetries.
        const uint64_t expectedOrbits[3]={39747,546,11};
        const uint64_t expectedLabels[3]={150437760,1908352,10160};
        for (int s=54;s<=56;++s) {
            check(sizes[s]==expectedOrbits[s-54] && labels[s]==expectedLabels[s-54],
                  "incomplete or inconsistent Q5 catalogue");
            receipt<<"Q5 size="<<s<<" orbits="<<sizes[s]<<" labeled="<<labels[s]<<'\n';
        }
        static Geometry geometry;
        std::map<std::pair<int,int>,Stats> totals;std::set<EdgeMask> canonical;
        bool printedLowerBound=false;
        vector<OutputRow> enumeration;
        for (const Rep &b:reps) {
            auto orbit=geometry.orbit(b.mask);
            check(int(orbit.size())==b.orbitSize,"incorrect input orbit multiplicity");
            check(canonical.insert(orbit.front()).second,"duplicate Q5 orbit");
            if (b.size==54) continue;
            std::map<Profile,vector<EdgeMask>> byProfile;
            for (auto x:orbit) byProfile[profile(x)].push_back(x);
            for (int sizeA=54;sizeA<=b.size;++sizeA) {
                int r=target-sizeA-b.size; if (r>target/6) continue;
                Stats &stats=totals[{sizeA,b.size}];
                for (auto &[pb,placements]:byProfile) {
                    vector<int> candidates;
                    for (auto &[pa,list]:groups[sizeA]) {
                        bool allowed=true;
                        for (int ax=0;ax<5;++ax) allowed&=(pa[ax]+pb[ax]>=r);
                        if (allowed) for (int a:list)
                            if (sizeA<b.size || a<=b.index) candidates.push_back(a);
                    }
                    if (candidates.empty()) continue;
                    for (EdgeMask x:placements) {
                        auto adj=adjacent(x);
                        for (int a:candidates)
                            if (examine(reps[a],b,x,adj,r,target,printedLowerBound,stats,
                                        enumerate ? &enumeration : nullptr)) return 0;
                    }
                }
            }
        }
        for (auto &[key,s]:totals) {
            receipt<<"facets="<<key.first<<'+'<<key.second<<" min-axis-compatible="
                   <<s.placements<<" feasible="<<s.feasible;
            if (enumerate || target==131) receipt<<" rung-sets="<<s.rungSets;
            if (target==131) receipt<<" raw-empty="<<s.rawEmpty<<" raw-empty-in-facet="<<s.rawFacetEmpty;
            else if (target==132 && !enumerate) receipt<<" feasible-with-empty-facet="<<s.facetCandidates
                                         <<" forced-transverse-tests="<<s.transverseTests;
            receipt<<'\n';
        }
        if (enumerate) {
            std::sort(enumeration.begin(),enumeration.end());
            check(std::adjacent_find(enumeration.begin(),enumeration.end())==enumeration.end(),
                  "duplicate raw representative");
            for (auto &[a,b,r]:enumeration) {
                std::cout<<hex(a)<<' '<<hex(b)<<' '<<std::hex<<std::setfill('0')
                         <<std::setw(8)<<r<<std::dec<<'\n';
            }
            receipt<<"Distinct raw triples="<<enumeration.size()<<'\n';
        }
        if (target==131) {
            std::map<int,std::array<uint64_t,3>> sum;
            uint64_t extensions=0;
            for (auto &[key,s]:totals) extensions+=s.scaledExtensions;
            for (auto &[key,s]:totals) for (auto &[e,kinds]:s.weighted)
                for (int k=0;k<3;++k) sum[e][k]+=kinds[k];
            for (auto &[e,kinds]:sum) {
                for (auto &n:kinds) {check(n%60==0,"fractional labelled census");n/=60;}
                receipt<<"empty-faces="<<e<<" labelled="<<kinds[0]+kinds[1]+kinds[2];
                if (e) receipt<<" direct-add="<<kinds[0]<<" axis-exchange-only="<<kinds[1]
                              <<" no-axis-gain="<<kinds[2];
                receipt<<'\n';
            }
            check(extensions%(60*132)==0,"deletion incidence mismatch");
            receipt<<"labelled 131-to-132 one-edge extensions="<<extensions/60
                   <<" implied labelled 132 graphs="<<extensions/(60*132)<<'\n';
        } else if (target==132 && !enumerate)
            receipt<<"No 132-edge square-free Q6 with an empty coordinate face.\n";
        else if (target==133)
            receipt<<"No 133-edge square-free Q6. Every larger graph contains a 133-edge subgraph.\n";
    } catch (const std::exception &e) { std::cerr<<"error: "<<e.what()<<'\n';return 1; }
}
