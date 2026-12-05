// Test whether deleting at most K original edges can expose more additions
// individually than the number deleted. See q8_edit_radius.md for completeness.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <set>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

constexpr int max_budget=10;
using Key=unsigned __int128;
using Face=std::array<int,4>;
using Graph=std::array<bool,1024>;
struct Hash { std::size_t operator()(Key x)const {
    return std::uint64_t(x)^std::uint64_t(x>>64)*0x9e3779b97f4a7c15ULL;
} };
std::vector<Face> faces;
std::set<Graph> family;
std::array<std::vector<int>,1024> through;
void geometry() {
    std::array<std::array<int,8>,256> at{};
    int next=0;
    for(int i=0;i<8;++i) for(int v=0;v<256;++v) if(!(v&(1<<i))) {
        at[v][i]=at[v^(1<<i)][i]=next++;
    }
    for(int v=0;v<256;++v) for(int i=0;i<8;++i) for(int j=0;j<i;++j) {
        if(v&((1<<i)|(1<<j))) continue;
        Face f{at[v][i],at[v][j],at[v^(1<<i)][j],at[v^(1<<j)][i]};
        for(int e:f) through[e].push_back(faces.size());
        faces.push_back(f);
    }
    if(next!=1024 || faces.size()!=1792) throw std::runtime_error("cube geometry");
}
bool safe(const Graph& g) {
    for(auto f:faces)
        if(std::all_of(f.begin(),f.end(),[&](int e){return g[e];})) return false;
    return true;
}
struct Edge {
    int id;
    std::vector<std::array<int,3>> blockers;
};
struct Search {
    const Graph& g;
    int budget,seed,anchor;
    bool joint;
    std::vector<Edge> missing;
    std::array<std::vector<std::pair<int,unsigned>>,1024> breaks;
    std::array<std::vector<int>,1024> neighboring;
    std::array<int,max_budget+1> small{};
    std::array<int,max_budget> del{};
    std::unordered_set<Key,Hash> seen;
    std::uint64_t& calls;
    Search(const Graph& base,int k,int i,std::uint64_t& counter,bool joint_moves):g(base),budget(k),seed(i),joint(joint_moves),calls(counter) {
        for(int e=0;e<1024;++e) if(!g[e]) {
            Edge m{e,{}};
            for(int f:through[e]) {
                std::array<int,3> b{};int n=0;
                for(int v:faces[f]) if(g[v]) b[n++]=v;
                if(n==3) m.blockers.push_back(b);
            }
            if(int(m.blockers.size())<=k) missing.push_back(m);
        }
        std::sort(missing.begin(),missing.end(),[](auto& a,auto& b){
            return a.blockers.size()!=b.blockers.size()?a.blockers.size()>b.blockers.size():a.id<b.id;
        });
        for(int m=0;m<int(missing.size());++m)
            for(int j=0;j<int(missing[m].blockers.size());++j)
                for(int d:missing[m].blockers[j]) breaks[d].push_back({m,1u<<j});
        if(joint) for(int m=0;m<int(missing.size());++m) {
            for(int f:through[missing[m].id]) for(int e:faces[f])
                if(g[e]) neighboring[e].push_back(m);
        }
        for(int r=0;r<=budget;++r) {
            while(small[r]<int(missing.size()) && int(missing[small[r]].blockers.size())>r) ++small[r];
        }
    }
    bool seek_actual(Graph& h,const std::vector<int>& opened,int first,int n) {
        if(!n) {
            if(!safe(h)) return false;
            if(std::count(h.begin(),h.end(),true)!=683) throw std::runtime_error("witness size");
            std::cout<<"683-edge square-free graph ";
            for(int j=255;j>=0;--j) {
                int d=0;for(int b=0;b<4;++b) d+=int(h[4*j+b])<<b;
                std::cout<<"0123456789abcdef"[d];
            }
            std::cout<<'\n';return true;
        }
        for(int j=first;j+n<=int(opened.size());++j) {
            int e=opened[j];
            h[e]=true;
            if(seek_actual(h,opened,j+1,n-1)) return true;
            h[e]=false;
        }
        return false;
    }
    void joint_subsets(Graph& h,const std::vector<int>& added,int first,int need,int depth,bool surplus) {
        if(need) {
            for(int j=first;j+need<=int(added.size());++j) {
                h[added[j]]=true;
                joint_subsets(h,added,j+1,need-1,depth,surplus);
                h[added[j]]=false;
            }
            return;
        }
        for(const auto& f:faces) {
            if(!std::all_of(f.begin(),f.end(),[&](int e){return h[e];})) continue;
            if(surplus && depth<budget) {
                // A genuine completion that includes these additions deletes
                // an original edge of the first currently full square.
                for(int e:f) if(g[e]) { del[depth]=e;visit(depth+1); }
            }
            return;
        }
        if(!surplus && family.contains(h)) return;
        const int count=int(std::count(h.begin(),h.end(),true));
        if(count!=682+int(surplus)) throw std::runtime_error("witness size");
        std::cout<<count<<"-edge "<<(surplus?"gain":"new neutral graph")<<" from seed "<<seed<<' ';
        for(int j=255;j>=0;--j) {
            int d=0;for(int b=0;b<4;++b) d+=int(h[4*j+b])<<b;
            std::cout<<"0123456789abcdef"[d];
        }
        std::cout<<std::endl;std::exit(0);
    }
    void visit(int depth) {
        ++calls;
        if(depth<budget) {
            auto a=del;
            std::sort(a.begin(),a.begin()+depth);
            Key key=1;
            for(int j=0;j<depth;++j) key=(key<<10)|a[j];
            if(!seen.insert(key).second) return;
        }
        std::array<unsigned char,342> mask{};
        std::array<int,21*max_budget> touched{};
        int n=0;
        for(int j=0;j<depth;++j) for(auto [m,b]:breaks[del[j]]) {
            if(m<anchor) continue;
            if(!mask[m]) touched[n++]=m;
            mask[m]|=static_cast<unsigned char>(b);
        }
        if(joint) {
            std::array<bool,342> observed{};
            for(int j=0;j<n;++j) observed[touched[j]]=true;
            for(int j=0;j<depth;++j) for(int m:neighboring[del[j]])
                if(m>=anchor && !observed[m]) {
                    observed[m]=true;touched[n++]=m;
                }
        }
        const int room=budget-depth, split=std::max(anchor,small[room]);
        int count=int(missing.size())-std::max(anchor,small[0]);
        int possible=int(missing.size())-split;
        std::array<std::pair<int,unsigned>,21*max_budget> candidates{};
        int extendible=0;
        for(int j=0;j<n;++j) {
            int m=touched[j];
            unsigned uncovered=((1u<<missing[m].blockers.size())-1)&~unsigned(mask[m]);
            if(!uncovered && !missing[m].blockers.empty()) ++count;
            if(std::popcount(uncovered)<=room) {
                possible+=m<split;
                if(uncovered) candidates[extendible++]={m,uncovered};
            }
        }
        if(joint && count>=depth && count>0) {
            std::vector<int> opened;
            for(int m=anchor;m<int(missing.size());++m)
                if(mask[m]==(1u<<missing[m].blockers.size())-1) opened.push_back(missing[m].id);
            if(int(opened.size())!=count || opened.front()!=missing[anchor].id)
                throw std::runtime_error("exposed anchor");
            Graph h=g;
            for(int j=0;j<depth;++j) h[del[j]]=false;
            h[opened.front()]=true;
            if(depth) joint_subsets(h,opened,1,depth-1,depth,false);
            if(count>depth) joint_subsets(h,opened,1,depth,depth,true);
        }
        if(!joint && count>depth) {
            std::vector<int> opened;
            Graph h=g;
            for(int j=0;j<depth;++j) h[del[j]]=false;
            for(int m=anchor;m<int(missing.size());++m) {
                int e=missing[m].id;h[e]=true;
                if(safe(h)) opened.push_back(e);
                h[e]=false;
            }
            if(int(opened.size())!=count) throw std::runtime_error("exposure count");
            std::cout<<"positive individual exposure at seed "<<seed<<", deletions";
            for(int j=0;j<depth;++j) std::cout<<' '<<del[j];
            std::cout<<", individually exposed";
            for(int e:opened) std::cout<<' '<<e;
            std::cout<<'\n';
            if(!seek_actual(h,opened,0,depth+1)) std::cout<<"This deletion set gives no joint gain among these additions.\n";
            std::exit(0);
        }
        if(room==0 || possible<depth+1+int(!joint)) return;
        for(int j=0;j<extendible;++j) {
            auto [m,u]=candidates[j];add_blockers(depth,m,u);
        }
    }
    void add_blockers(int depth,int m,unsigned remaining) {
        if(!remaining) {visit(depth);return;}
        unsigned bit=remaining&-remaining;
        for(int e:missing[m].blockers[std::countr_zero(bit)]) {
            del[depth]=e;add_blockers(depth+1,m,remaining^bit);
        }
    }
    void run() {
        for(anchor=0;anchor<int(missing.size());++anchor) {
            seen.clear();
            if(int(missing.size())-anchor<int(missing[anchor].blockers.size())+int(!joint)) continue;
            add_blockers(0,anchor,(1u<<missing[anchor].blockers.size())-1);
        }
    }
};
int main(int argc,char**argv) {
    if(argc<3 || argc>6) return 2;
    int budget=std::stoi(argv[2]),first=argc>3?std::stoi(argv[3]):0,limit=argc>4?std::stoi(argv[4]):1000000;
    if(budget<0 || budget>max_budget || first<0 || limit<1) return 2;
    bool joint=argc==6 && std::string(argv[5])=="joint";
    if(argc==6 && !joint) return 2;
    geometry();
    std::ifstream f(argv[1]);if(!f) return 2;
    std::string s;std::vector<Graph> inputs;
    while(f>>s) {
        if(s.size()!=256) return 2;
        Graph g{};
        for(int i=0;i<256;++i) {
            unsigned d=std::stoul(s.substr(i,1),nullptr,16);
            for(int j=0;j<4;++j) g[4*(255-i)+j]=d&(1u<<j);
        }
        if(std::count(g.begin(),g.end(),true)!=682 || !safe(g) || !family.insert(g).second) return 2;
        inputs.push_back(g);
    }
    if(first>=int(inputs.size())) return 2;
    std::uint64_t calls=0;
    int stop=std::min(int(inputs.size()),first+limit);
    for(int ix=first;ix<stop;++ix) {
        Search solver(inputs[ix],budget,ix,calls,joint);solver.run();
        std::cout<<"through seed "<<ix<<" cumulative linked states "<<calls<<std::endl;
    }
    std::cout<<(joint?"No linked gain or external neutral completion":"No positive individual exposure")
             <<" through "<<budget<<" deletions on "<<stop-first<<" seeds.\n";
}
