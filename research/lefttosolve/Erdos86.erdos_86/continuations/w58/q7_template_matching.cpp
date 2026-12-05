// Independent Q7 neutral-move and empty-face audit using vertex-deleted matchings.
// c++ -std=c++20 -O3 q7_template_matching.cpp -o q7_template_matching
// ./q7_template_matching q7_orbit_masks.json
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using U64=uint64_t;
using Graph=std::array<uint8_t,448>;
using Face=std::array<int,4>;
static void check(bool ok,const char* message) {if(!ok) throw std::runtime_error(message);}
static int edge(int x,int i) {return 64*i+(x&((1<<i)-1))+((x>>(i+1))<<i);}
static int first(U64 x) {return std::countr_zero(x);}
static U64 bit(int i) {return U64(1)<<i;}
static U64 universe(int n) {return n==64 ? ~U64(0) : bit(n)-1;}
struct Pair {int l,r,a,b;};
struct Template {std::vector<int> l,r;std::vector<Pair> faces;};

static Template prepare(const Graph &moving,const std::vector<Face>& faces) {
    std::array<std::vector<int>,448> adj{};
    std::vector<Face> affected;
    for(auto f:faces) {
        Face v{};int a=0,b=2;
        for(int k:f) {
            if(moving[k]) {check(a<2,"four moving sides on one square");v[a++]=k;}
            else if(b<4) v[b++]=k;
        }
        if(!a) continue;
        check(a==2 && b==4,"unexpected number of moving sides");
        affected.push_back(v); adj[v[0]].push_back(v[1]);adj[v[1]].push_back(v[0]);
    }
    std::array<int,448> side,slot{};side.fill(-1);Template t;
    for(int u=0;u<448;++u) if(moving[u] && side[u]<0) {
        side[u]=0;std::vector<int> stack{u};
        while(!stack.empty()) {
            int v=stack.back();stack.pop_back();
            for(int w:adj[v]) {
                if(side[w]<0) {side[w]=1-side[v];stack.push_back(w);}
                else check(side[w]!=side[v],"non-bipartite template");
            }
        }
    }
    for(int u=0;u<448;++u) if(moving[u]) {
        auto &dest=side[u]?t.r:t.l;slot[u]=int(dest.size());dest.push_back(u);
    }
    check(t.l.size()<=64 && t.r.size()<=64,"site classes exceed 64");
    for(auto f:affected) {
        if(side[f[0]]) std::swap(f[0],f[1]);
        t.faces.push_back({slot[f[0]],slot[f[1]],f[2],f[3]});
    }
    return t;
}

static std::vector<Template> templates(int d,unsigned table,const std::vector<Face>& faces) {
    std::vector<int> order(d);for(int i=0;i<d;++i) order[i]=i;
    std::set<unsigned> tables;
    do {
        for(int tr=0;tr<(1<<d);++tr) {
            unsigned word=0;
            for(int v=0;v<(1<<d);++v) {
                int w=tr;
                for(int j=0;j<d;++j) if(v&(1<<j)) w^=1<<order[j];
                word|=((table>>w)&1u)<<v;
            }
            tables.insert(std::min(word,word^((1u<<(1<<d))-1)));
        }
    } while(std::next_permutation(order.begin(),order.end()));
    std::vector<Template> out;
    for(int axes=0;axes<128;++axes) if(std::popcount(unsigned(axes))==d) {
        int image[128]{};
        for(int x=0;x<128;++x) {
            int k=0;
            for(int j=0;j<7;++j) if(axes&(1<<j)) image[x]|=((x>>j)&1)<<k++;
        }
        for(auto word:tables) {
            Graph moving{};
            for(int x=0;x<128;++x) for(int j=0;j<7;++j) if(!(x&(1<<j)))
                moving[edge(x,j)]=((word>>image[x])^(word>>image[x^(1<<j)]))&1;
            out.push_back(prepare(moving,faces));
        }
    }
    return out;
}

using Adj=std::array<U64,64>;
static bool reaches(const Adj &adj,U64 left,U64 right,int target) {
    if(target<=0) return true;
    int count=0;std::array<int,64> owner;owner.fill(-1);
    U64 freeLeft=left,freeRight=right;
    for(U64 q=left;q;q&=q-1) {
        int u=first(q);U64 possible=adj[u]&freeRight;
        if(possible) {
            int v=first(possible);owner[v]=u;freeLeft^=bit(u);freeRight^=bit(v);
            if(++count==target) return true;
        }
    }
    auto augment=[&](auto &&self,int u,U64 &seen)->bool {
        U64 options=adj[u]&right&~seen;
        while(options) {
            int v=first(options);seen|=bit(v);
            if(owner[v]<0 || self(self,owner[v],seen)) {owner[v]=u;return true;}
            options&=~seen;
        }
        return false;
    };
    for(U64 q=freeLeft;q;q&=q-1) {
        U64 seen=0;
        if(augment(augment,first(q),seen) && ++count==target) return true;
    }
    return false;
}
int main(int argc,char **argv) {
  try {
    bool local=argc==3 && std::string(argv[2])=="--local-masks";
    check(argc==2 || local,"usage: q7_template_matching q7_orbit_masks.json | local_masks.txt --local-masks");
    std::ifstream in(argv[1]);check(bool(in),"cannot open catalogue");
    std::vector<Graph> graphs;std::string line;
    while(std::getline(in,line)) {
        if(!local) {
            auto lo=line.find('"'),hi=line.rfind('"');
            if(lo==line.npos || hi-lo!=113) continue;
            line=line.substr(lo+1,112);
        } else check(line.size()==112,"expected one 112-digit local hex mask per line");
        Graph graph{};
        for(int e=0;e<448;++e) {
            int pos=local ? 447-e : e;
            char c=line[pos/4];int z= c>='0'&&c<='9' ? c-'0' : c>='a'&&c<='f' ? c-'a'+10 : -1;
            check(z>=0,"invalid 112-digit hexadecimal mask");graph[e]=(z>>(3-pos%4))&1;
        }
        graphs.push_back(graph);
    }
    std::vector<Face> squares;
    for(int i=0;i<7;++i) for(int j=i+1;j<7;++j) for(int x=0;x<128;++x)
        if(!(x&((1<<i)|(1<<j)))) squares.push_back({edge(x,i),edge(x^(1<<j),i),
                                                    edge(x,j),edge(x^(1<<i),j)});
    check((local ? !graphs.empty() : graphs.size()==180) && squares.size()==672,
          "unexpected catalogue or geometry");
    if(local) std::cout<<"Local input masks="<<graphs.size()<<'\n';
    for(auto &g:graphs) {
        check(std::count(g.begin(),g.end(),1)==304,"wrong edge count");
        for(auto f:squares) {int n=g[f[0]]+g[f[1]]+g[f[2]]+g[f[3]];check(n>0&&n<4,"bad face");}
    }
    for(auto [d,word]:std::vector<std::pair<int,unsigned>>{{1,2},{2,2},{3,0x2e},{3,0x8e},{4,0x1bd8}}) {
        auto family=templates(d,word,squares);
        uint64_t tests=0,flexible=0,emptyMoves=0,emptySites=0,forcingTests=0;
        for(auto &g:graphs) for(auto &t:family) {
            ++tests;Adj adj{};int kept=0;
            for(int e:t.l) kept+=g[e];
            for(int e:t.r) kept+=g[e];
            U64 l=universe(t.l.size()),r=universe(t.r.size());
            int m=int(t.l.size()+t.r.size())-kept;
            for(auto p:t.faces) if(g[p.a]&&g[p.b]) adj[p.l]|=bit(p.r);
            check(reaches(adj,l,r,m),"strictly larger replacement possible");
            bool other=false;
            for(int j=0;j<int(t.l.size())&&!other;++j)
                if(g[t.l[j]]) other=!reaches(adj,l^bit(j),r,m);
            for(int j=0;j<int(t.r.size())&&!other;++j)
                if(g[t.r[j]]) other=!reaches(adj,l,r^bit(j),m);
            if(!other) continue;
            ++flexible;bool empties=false;
            for(auto p:t.faces) if(!g[p.a]&&!g[p.b]) {
                ++forcingTests;
                if(!reaches(adj,l^bit(p.l),r^bit(p.r),m-1)) {
                    if(!emptySites) std::cout<<"first possible empty: source-index="<<(&g-graphs.data())
                                             <<" family-index="<<(&t-family.data())<<" deleted-physical-edges="
                                             <<t.l[p.l]<<','<<t.r[p.r]<<'\n';
                    ++emptySites;empties=true;
                }
            }
            emptyMoves+=empties;
        }
        std::cout<<"d="<<d<<" table="<<std::hex<<word<<std::dec<<" templates="<<family.size()
                 <<" searches="<<tests<<" flexible="<<flexible
                 <<" vacancy-tests-on-flexible="<<forcingTests<<" attainable-empty-faces="<<emptySites
                 <<" searches-permitting-empty="<<emptyMoves<<std::endl;
    }
  } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
