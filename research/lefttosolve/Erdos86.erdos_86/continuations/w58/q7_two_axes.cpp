// Exact simultaneous replacement of two full directions. With the default
// dimension 7, seek 304 edges and an empty square. Compile with
// -DCUBE_DIMENSION=8 to seek a 683-edge improvement on local Q8 masks.
// Both modes support an optional half-open seed range [begin,end).
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <stdexcept>

#ifndef CUBE_DIMENSION
#define CUBE_DIMENSION 7
#endif
static constexpr int dimension=CUBE_DIMENSION;
static_assert(dimension==7 || dimension==8);
static constexpr int vertices=1<<dimension, rowLength=vertices/2;
static constexpr int edgeCount=dimension*rowLength, sites=rowLength/2;
static constexpr int hexDigits=edgeCount/4, seedSize=dimension==7?304:682;
using U=uint64_t;
using Graph=std::array<bool,edgeCount>;
using Face=std::array<int,4>;
using Bans=std::array<U,4>;
using Adj=std::array<U,sites/2>;
static U bit(int u) {return U(1)<<u;}
static int first(U x) {return std::countr_zero(x);}
static int pop(U x) {return std::popcount(x);}
static void check(bool ok,const char *s) {if(!ok) throw std::runtime_error(s);}
static int edge(int x,int i) {return i*rowLength+(x&((1<<i)-1))+((x>>(i+1))<<i);}
static int removeBit(int x,int i) {return (x&((1<<i)-1))+((x>>(i+1))<<i);}
static int siteOf(int x,int i,int j) {return removeBit(removeBit(x,j),i);}
static std::vector<Face> faces() {
    std::vector<Face> s;
    for(int i=0;i<dimension;++i) for(int j=i+1;j<dimension;++j) for(int x=0;x<vertices;++x)
        if(!(x&((1<<i)|(1<<j)))) s.push_back({edge(x,i),edge(x^(1<<j),i),
                                                edge(x,j),edge(x^(1<<i),j)});
    return s;
}
static std::vector<Graph> readSeed(const char* path,bool local) {
    std::ifstream in(path);check(bool(in),"could not open released seed list");
    std::vector<Graph> gs;std::string line;
    while(std::getline(in,line)) {
        if(!local) {
            auto a=line.find('"'),b=line.rfind('"');
            if(a==line.npos || b-a!=size_t(hexDigits+1)) continue;
            line=line.substr(a+1,hexDigits);
        } else check(line.size()==hexDigits,"invalid local mask length");
        Graph g{};
        for(int e=0;e<edgeCount;++e) {
            int k=local ? edgeCount-1-e : e;
            char c=line[k/4];
            int z=c>='0'&&c<='9'?c-'0':c>='a'&&c<='f'?c-'a'+10:-1;
            check(z>=0,"bad hex");
            g[e]=(z>>(3-k%4))&1;
        }
        gs.push_back(g);
    }
    check(local ? !gs.empty() : gs.size()==180,"unexpected seed count");
    return gs;
}
static std::string asHex(const Graph& g) {
    std::string s;
    for(int k=hexDigits-1;k>=0;--k) {
        int z=0;
        for(int j=0;j<4;++j) z|=int(g[k*4+j])<<j;
        s.push_back("0123456789abcdef"[z]);
    }
    return s;
}
static int siteVertex(int k,int side) {return (k<<1)|(std::popcount(unsigned(k))%2^side);}
struct Opt {int count;U chosen;};
struct Block {
    Adj neighbors{};
    std::unordered_map<U,Opt> cache;
    Opt solve(U banned) {
        auto old=cache.find(banned);if(old!=cache.end()) return old->second;
        U left=0,right=0;
        for(int u=0;u<sites;++u) if(!(banned&bit(u)))
            (pop(u)%2?right:left)|=bit(u>>1);
        std::array<int,sites/2> owner;owner.fill(-1);
        auto augment=[&](auto&& self,int u,U& visited)->bool {
            U options=neighbors[u]&right&~visited;
            while(options) {
                int v=first(options);visited|=bit(v);
                if(owner[v]<0 || self(self,owner[v],visited)) {owner[v]=u;return true;}
                options&=~visited;
            }
            return false;
        };
        U free=left;int m=0;
        for(U todo=left;todo;todo&=todo-1) {
            U seen=0;int u=first(todo);
            if(augment(augment,u,seen)) {++m;free^=bit(u);}
        }
        U lz=free,rz=0;
        while(free) {
            U n=0;
            for(;free;free&=free-1) n|=neighbors[first(free)];
            n&=right&~rz;rz|=n;
            for(;n;n&=n-1) {
                int u=owner[first(n)];check(u>=0,"nonmaximum matching");
                if(!(lz&bit(u))) {lz|=bit(u);free|=bit(u);}
            }
        }
        U chosen=0;
        for(U q=lz;q;q&=q-1) chosen|=bit(siteVertex(first(q),0));
        for(U q=right&~rz;q;q&=q-1) chosen|=bit(siteVertex(first(q),1));
        check(pop(chosen)==pop(left)+pop(right)-m,"invalid matching certificate");
        return cache.emplace(banned,Opt{pop(chosen),chosen}).first->second;
    }
};
struct Hash {
    size_t operator()(const Bans &b) const {
        size_t h=1469598103934665603ull;
        for(U x:b) {h^=x;h*=1099511628211ull;} return h;
    }
};
struct Count {uint64_t pairs=0,vacancies=0,nodes=0,quick=0,conflicts=0;};
struct Search {
    std::array<Block,4> blocks;
    std::array<std::array<int,sites>,4> physical{};
    std::vector<std::pair<Bans,int>> vacancies;
    std::unordered_set<Bans,Hash> failed;
    Bans solution{};
    Count &stats;
    int need=0,singletons=0,singletonFace=-1,singletonEdge=-1;
    Search(const Graph &g,int i,int j,const std::vector<Face> &all,Count &s):stats(s) {
        std::array<int,edgeCount> group,site{};group.fill(-1);
        for(int x=0;x<vertices;++x) {
            for(int axis:{i,j}) if(!(x&(1<<axis))) {
                int h=axis==i?((x>>j)&1):2+((x>>i)&1),u=siteOf(x,i,j),e=edge(x,axis);
                physical[h][u]=e;group[e]=h;site[e]=u;need+=g[e];
            }
        }
        for(int k=0;k<int(all.size());++k) {
            Bans ban{};int hits=0,nfixed=0,h=-1,u=-1,v=-1;
            for(int e:all[k]) {
                if(group[e]<0) nfixed+=g[e];
                else {h=group[e];ban[h]|=bit(site[e]);if(hits==0) u=site[e];else v=site[e];++hits;}
            }
            if(!hits) {check((dimension==8 || nfixed>0) && nfixed<4,"invalid untouched seed face");continue;}
            if(dimension==7 && nfixed==0) {
                vacancies.emplace_back(ban,k);
                int kept=0,sole=-1;
                for(int e:all[k]) if(g[e]) {++kept;sole=e;}
                if(kept==1) {
                    ++singletons;
                    if(singletonFace<0) {singletonFace=k;singletonEdge=sole;}
                }
            }
            if(hits==2 && nfixed==2) {
                check(pop(ban[h])==2,"conflicting sites in distinct blocks");
                if(pop(u)%2) std::swap(u,v);
                check(!(pop(u)%2) && pop(v)%2,"nonbipartite site edge");
                blocks[h].neighbors[u>>1]|=bit(v>>1);
            }
        }
        if(dimension==8) { ++need; vacancies.emplace_back(Bans{},-1); }
    }
    bool search(const Bans& ban) {
        ++stats.nodes;
        if(failed.count(ban)) return false;
        std::array<Opt,4> opt;int total=0;U collision=~U(0);
        for(int h=0;h<4;++h) {
            opt[h]=blocks[h].solve(ban[h]);total+=opt[h].count;collision&=opt[h].chosen;
        }
        if(total<need) {++stats.quick;return false;}
        if(pop(collision)<=total-need) {
            for(int h=0;h<4;++h) solution[h]=opt[h].chosen;
            solution[0]&=~collision;
            int excess=total-pop(collision)-need;
            for(int h=0;h<4 && excess;++h) while(solution[h] && excess) {
                solution[h]&=solution[h]-1;--excess;
            }
            check(excess==0,"could not trim solution");
            return true;
        }
        ++stats.conflicts;
        // Each listed collision is a separate four-edge central square.
        // Any feasible completion must omit at least one of its four sites.
        // Prefer a site whose individual deletions lower many block optima.
        int chosen=-1,best=-1;
        for(U sites=collision;sites;sites&=sites-1) {
            int u=first(sites),score=0;
            for(int h=0;h<4;++h) score+=opt[h].count-blocks[h].solve(ban[h]|bit(u)).count;
            if(score>best) {chosen=u;best=score;if(best==4) break;}
        }
        for(int h=0;h<4;++h) {
            Bans next=ban;next[h]|=bit(chosen);
            if(search(next)) return true;
        }
        failed.insert(ban);return false;
    }
};
int main(int argc,char **argv) {
  try {
    const bool explicitLocal=argc>2 && std::string(argv[2])=="--local-masks";
    const bool local=explicitLocal || dimension==8;
    const int firstIndex=explicitLocal?3:2;
    check(argc==firstIndex || argc==firstIndex+2,
          "usage: q7_two_axes input [--local-masks] [seed_begin seed_end]");
    auto gs=readSeed(argv[1],local);auto fs=faces();
    int lo=argc>firstIndex?std::stoi(argv[firstIndex]):0;
    int hi=argc>firstIndex?std::stoi(argv[firstIndex+1]):int(gs.size());
    check(lo>=0 && lo<hi && hi<=int(gs.size()),"invalid index range");
    Count count;int minSingletons=672;
    for(int k=lo;k<hi;++k) {
        const auto &g=gs[k];check(std::count(g.begin(),g.end(),true)==seedSize,"seed size");
        for(auto f:fs) {int n=g[f[0]]+g[f[1]]+g[f[2]]+g[f[3]];check((dimension==8 || n>0)&&n<4,"bad seed face");}
        for(int i=0;i<dimension;++i) for(int j=i+1;j<dimension;++j) {
            ++count.pairs;Search model(g,i,j,fs,count);
            minSingletons=std::min(minSingletons,model.singletons);
            if(dimension==7 && count.pairs==1 && model.singletons)
                std::cout<<"303 witness: seed="<<k<<" axes="<<i<<','<<j
                         <<" delete edge="<<model.singletonEdge<<" empty face="<<model.singletonFace<<'\n';
            for(const auto &[ban,q]:model.vacancies) {
                ++count.vacancies;
                if(!model.search(ban)) continue;
                Graph target=g;
                for(int h=0;h<4;++h) for(int u=0;u<sites;++u)
                    target[model.physical[h][u]]=(model.solution[h]&bit(u))!=0;
                check(std::count(target.begin(),target.end(),true)==seedSize+(dimension==8),"target size");
                int holes=0;
                for(auto f:fs) {
                    int n=target[f[0]]+target[f[1]]+target[f[2]]+target[f[3]];
                    check(n<4,"full face in witness");holes+=n==0;
                }
                check(dimension==8 || holes>0,"witness has no empty square");
                std::cout<<seedSize+(dimension==8)<<"-edge witness seed="<<k<<" axes="<<i<<','<<j<<" face="<<q
                         <<" empty-faces="<<holes<<" mask="<<asHex(target)<<std::endl;
                return 0;
            }
        }
        if((k+1-lo)%20==0) std::cout<<"checked seeds through index "<<k<<std::endl;
    }
    std::cout<<(dimension==7?"No vacant 304-edge completion":"No 683-edge completion")<<" for seeds ["<<lo<<','<<hi<<"). Pairs="<<count.pairs
             <<(dimension==7?" candidate faces=":" gain tests=")<<count.vacancies<<" search nodes="<<count.nodes<<" upper-bound rejections="
             <<count.quick<<" branching nodes="<<count.conflicts<<std::endl;
    if(dimension==7) std::cout<<"Minimum singleton faces whose retained edge may be deleted per pair="
             <<minSingletons<<std::endl;
  } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
