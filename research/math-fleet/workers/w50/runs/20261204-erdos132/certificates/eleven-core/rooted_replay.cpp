#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Word = std::array<int,11>;
using Matrix = std::array<Word,11>;
using Code = std::uint64_t;

struct Model { int id, n; Matrix m{}; };
struct Cut { int size; Word vertices{}; };
struct Star { Word colour{}; int diameters = 0; };
constexpr int D = 4;
int k;
Matrix edges{};
std::vector<Model> models;
std::array<std::unordered_set<Code>,9> catalogue;
std::array<std::vector<Cut>,12> all_cuts;
std::vector<Star> stars;
std::vector<int> chosen;
std::unordered_map<Code,unsigned> pair_cache;
std::array<Code,12> visited{};
Code survivors=0;
int show=3;

// Two bits per edge after first-occurrence renaming. Five colours need no
// restriction from the four-distance catalogue.
bool pattern(const Matrix &m, const Word &v, int n, Code &code) {
    std::array<int,5> names{-1,-1,-1,-1,-1};
    int used=0;
    code=0;
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
        int c=m[v[i]][v[j]];
        if(names[c]<0) {
            if(used==4) return false;
            names[c]=used++;
        }
        code=(code<<2)|names[c];
    }
    return true;
}

void load(const char* path) {
    std::ifstream file(path);
    if(!file) throw std::runtime_error("cannot open model bank");
    int id,n; char flag; std::string s;
    while(file>>id>>flag>>n>>s) if(flag=='K') {
        if(int(s.size())!=n*(n-1)/2) throw std::runtime_error("invalid edge count");
        Model t{id,n,{}};
        int at=0;
        for(int a=0;a<n;a++) for(int b=a+1;b<n;b++)
            t.m[a][b]=t.m[b][a]=s.at(at++)-'0';
        models.push_back(t);
        if(n>8) continue;
        Word v{};
        std::iota(v.begin(),v.begin()+n,0);
        do {
            Code c;
            if(!pattern(t.m,v,n,c)) throw std::runtime_error("inconsistent palette");
            catalogue[n].insert(c);
        } while(std::next_permutation(v.begin(),v.begin()+n));
    }
    for(int n=4;n<=11;n++) for(int mask=0;mask<(1<<n);mask++) {
        int l=std::popcount(unsigned(mask));
        if(l<4 || l>8) continue;
        Cut c{l,{}};
        int j=0;
        for(int i=0;i<n;i++) if(mask>>i&1) c.vertices[j++]=i;
        all_cuts[n].push_back(c);
    }
    for(auto &cuts:all_cuts)
        std::stable_sort(cuts.begin(),cuts.end(),[](auto &a, auto &b){return a.size<b.size;});
}

bool circle_condition(const Word &v) {
    for(int a=0;a<5;a++) for(int b=a+1;b<5;b++) {
        int first=-1; bool equal=true;
        for(int i=0;i<5;i++) if(i!=a && i!=b) {
            int pair=5*edges[v[i]][v[a]]+edges[v[i]][v[b]];
            if(first==-1) first=pair;
            else if(first!=pair) {equal=false; break;}
        }
        if(equal) return false;
    }
    return true;
}

using Cuts=std::vector<Cut>;
bool valid(const Cuts &cuts) {
    for(const auto &c:cuts) {
        Code key;
        if(pattern(edges,c.vertices,c.size,key) && !catalogue[c.size].contains(key)) return false;
        if(c.size==5 && !circle_condition(c.vertices)) return false;
    }
    return true;
}
Cuts new_cuts(int n, int last, int require, int extra) {
    Cuts result;
    for(auto c:all_cuts[n]) {
        int required=0, external=0;
        for(int i=0;i<c.size;i++) {
            int v=c.vertices[i];
            if(v==last || v==require) required++;
            if(v>=k) external++;
        }
        if(required==2 && external>=extra) result.push_back(c);
    }
    return result;
}
void write_star(int v, const Star &s) {
    for(int i=0;i<k;i++) edges[i][v]=edges[v][i]=s.colour[i];
}
// Every non-root site meets a diameter edge leading into a maximal root.
void make_stars(int pos, Star &s, const std::vector<Cuts> &cuts) {
    if(pos==k) {
        if(s.diameters && s.diameters+10-k<=7) stars.push_back(s);
        return;
    }
    for(int c=0;c<5;c++) {
        s.colour[pos]=c;
        edges[pos][k]=edges[k][pos]=c;
        s.diameters+=(c==D);
        if(s.diameters+10-k<=7 && valid(cuts[pos])) make_stars(pos+1,s,cuts);
        s.diameters-=(c==D);
    }
}

unsigned compatible(int s,int t,const Cuts &cuts) {
    Code key=(Code(s)<<32)|unsigned(t);
    auto existing=pair_cache.find(key);
    if(existing!=pair_cache.end()) return existing->second;
    // The caller's partial matrix is restored before trying full extensions.
    write_star(k,stars[s]); write_star(k+1,stars[t]);
    unsigned result=0;
    for(int c=0;c<5;c++) {
        edges[k][k+1]=edges[k+1][k]=c;
        if(valid(cuts)) result|=1u<<c;
    }
    pair_cache[key]=result;
    return result;
}

std::array<std::array<Cuts,11>,11> incremental;
Cuts pair_cuts;
std::array<int,5> counts{};
bool room(int n,int remaining_diameters) {
    int left=55-n*(n-1)/2, deficit=0;
    for(int c=0;c<4;c++) deficit+=std::max(0,12-counts[c]);
    return counts[D]+remaining_diameters<=7 && deficit+remaining_diameters<=left;
}
void extend(int start);
void extra_edges(int v,int i,const Word &masks,int next) {
    if(i==v) {
        if(room(v+1,10-v)) extend(next);
        return;
    }
    for(int c=0;c<5;c++) if(masks[i]>>c&1) {
        edges[i][v]=edges[v][i]=c;
        counts[c]++;
        if(counts[D]+10-v<=7 && valid(incremental[v][i])) extra_edges(v,i+1,masks,next);
        counts[c]--;
    }
}
void extend(int start) {
    int v=k+int(chosen.size());
    visited[v]++;
    if(v==11) {
        if(counts[D]>=2) {
            survivors++;
            if(show-->0) {
                std::cout<<"candidate ";
                for(int a=0;a<11;a++) for(int b=a+1;b<11;b++) std::cout<<edges[a][b];
                std::cout<<'\n';
            }
        }
        return;
    }
    for(int t=start;t<int(stars.size());t++) {
        if(counts[D]+stars[t].diameters+10-v>7) continue;
        Word masks{};
        bool ok=true;
        // Pair compatibility uses two scratch rows in the same matrix.
        auto saved=edges;
        for(int j=0;j<int(chosen.size());j++) {
            masks[k+j]=compatible(chosen[j],t,pair_cuts);
            if(!masks[k+j]) {ok=false; break;}
        }
        edges=saved;
        if(!ok) continue;
        write_star(v,stars[t]);
        for(int j=0;j<k;j++) counts[stars[t].colour[j]]++;
        chosen.push_back(t);
        extra_edges(v,k,masks,t+1);
        chosen.pop_back();
        for(int j=0;j<k;j++) counts[stars[t].colour[j]]--;
    }
}

void run(const Model &root) {
    k=root.n; edges=root.m; stars.clear(); pair_cache.clear(); chosen.clear();
    counts.fill(0); visited.fill(0); survivors=0; show=3;
    for(int i=0;i<k;i++) for(int j=i+1;j<k;j++) counts[edges[i][j]]++;
    std::vector<Cuts> sc(k);
    for(int i=0;i<k;i++)
        for(auto c:new_cuts(k+1,i,k,1)) {
            bool ready=true;
            for(int j=0;j<c.size;j++) if(c.vertices[j]!=k && c.vertices[j]>i) ready=false;
            if(ready) sc[i].push_back(c);
        }
    Star star;
    make_stars(0,star,sc);
    pair_cuts=new_cuts(k+2,k,k+1,2);
    for(int v=k;v<11;v++) for(int i=k;i<v;i++)
        for(auto c:new_cuts(v+1,i,v,3)) {
            bool ready=true;
            for(int j=0;j<c.size;j++) if(c.vertices[j]!=v && c.vertices[j]>i) ready=false;
            if(ready) incremental[v][i].push_back(c);
        }
    std::cout<<"root "<<root.id<<" size "<<k<<" stars "<<stars.size()<<std::endl;
    extend(0);
    std::cout<<"result "<<root.id<<" stars "<<stars.size()<<" pairs "<<pair_cache.size()<<" nodes";
    for(int i=k;i<=11;i++) std::cout<<' '<<visited[i];
    std::cout<<" survivors "<<survivors<<std::endl;
    for(auto &row:incremental) for(auto &cuts:row) cuts.clear();
}
int main(int argc,char** argv) {
    if(argc!=4) throw std::runtime_error("usage: rooted_replay models.tsv first_id last_id");
    load(argv[1]);
    for(const auto &m:models)
        if(m.n>=6 && m.n<=9 && m.id>=std::stoi(argv[2]) && m.id<=std::stoi(argv[3])) run(m);
}
