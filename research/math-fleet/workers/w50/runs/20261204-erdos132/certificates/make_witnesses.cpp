// Search for explicit witnesses. A separate checker validates edge equalities directly.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Vertices = std::array<unsigned,10>;
using Graph = std::array<Vertices,10>;
using Key = unsigned __int128;
using Word = std::uint64_t;
struct Hash {
    std::size_t operator()(Key x) const {
        auto a=static_cast<Word>(x), b=static_cast<Word>(x>>64);
        a^=b*0x9e3779b97f4a7c15ULL; a^=a>>30; a*=0xbf58476d1ce4e5b9ULL;
        a^=a>>27; a*=0x94d049bb133111ebULL; return a^(a>>31);
    }
};
struct Model { unsigned n; bool kept; Graph edges{}; };
using OrbitTable=std::unordered_map<Key,Word,Hash>;

Key key_for(const Graph &g, const Vertices &sites, unsigned n) {
    unsigned palette[4]={4,4,4,4}, used=0; Key key=0;
    for(unsigned i=0;i<n;++i) for(unsigned j=i+1;j<n;++j) {
        auto &label=palette[g[sites[i]][sites[j]]];
        if(label==4) label=used++;
        key=(key<<2)|label;
    }
    return key;
}

std::vector<Model> read_models(const std::string &path) {
    std::ifstream file(path); std::vector<Model> models;
    unsigned id,n; char kind; std::string pattern;
    while(file>>id>>kind>>n>>pattern) {
        if(id!=models.size() || n>9 || pattern.size()!=n*(n-1)/2) throw std::runtime_error("bad model record");
        Model model{n,kind=='K'}; unsigned e=0;
        for(unsigned i=0;i<n;++i) for(unsigned j=i+1;j<n;++j) {
            auto c=static_cast<unsigned>(pattern[e++]-'0');
            if(c>=4) throw std::runtime_error("bad colour");
            model.edges[i][j]=model.edges[j][i]=c;
        }
        models.push_back(model);
    }
    if(models.empty() || models.size()>=65536) throw std::runtime_error("model range");
    return models;
}

std::array<OrbitTable,11> index_orbits(const std::vector<Model> &models,unsigned limit) {
    std::array<OrbitTable,11> result;
    for(unsigned id=0;id<models.size();++id) {
        const auto &m=models[id]; if(m.n>limit) continue;
        Vertices perm{}; std::iota(perm.begin(),perm.end(),0);
        do {
            Word ref=id;
            for(unsigned i=0;i<m.n;++i) ref|=Word(i)<<(16+4*perm[i]);
            auto [it,new_key]=result[m.n].try_emplace(key_for(m.edges,perm,m.n),ref);
            if(!new_key && (it->second&65535)!=id) throw std::runtime_error("duplicate model orbit");
        } while(std::next_permutation(perm.begin(),perm.begin()+m.n));
    }
    for(unsigned n=4;n<=limit;++n) std::cerr<<"index "<<n<<" "<<result[n].size()<<"\n";
    return result;
}

Word project(const std::vector<Model> &models,Word ref,const Vertices &subset,const Graph &g) {
    unsigned id=ref&65535; const auto &m=models[id]; Word out=id;
    Vertices image{}; unsigned colours[4]={4,4,4,4}; bool used[4]={};
    for(unsigned i=0;i<m.n;++i) {
        image[i]=subset[(ref>>(16+4*i))&15]; out|=Word(image[i])<<(16+4*i);
    }
    for(unsigned i=0;i<m.n;++i) for(unsigned j=i+1;j<m.n;++j) {
        auto src=m.edges[i][j], dst=g[image[i]][image[j]];
        if(colours[src]!=4 && colours[src]!=dst) throw std::runtime_error("edge mismatch in map");
        colours[src]=dst; used[dst]=true;
    }
    for(unsigned c=0;c<4;++c) {
        if(colours[c]==4) {
            auto z=std::find(used,used+4,false); if(z==used+4) throw std::runtime_error("palette mismatch");
            colours[c]=z-used; *z=true;
        }
        out|=Word(colours[c])<<(52+2*c);
    }
    return out;
}

void put_word(std::ostream &out,Word w) {
    char bytes[8];for(unsigned i=0;i<8;++i)bytes[i]=static_cast<char>(w>>(8*i));out.write(bytes,8);
}

void write_level(unsigned n,const std::vector<Model> &models,const std::array<OrbitTable,11>&table,
                 const std::string &prefix) {
    std::ofstream out(prefix+std::to_string(n)+".bin",std::ios::binary);
    if(!out) throw std::runtime_error("cannot open output");
    Vertices all{};std::iota(all.begin(),all.end(),0);
    std::array<std::vector<Vertices>,8> subsets;
    for(unsigned mask=1u<<(n-1); mask<(1u<<n);++mask) {
        unsigned k=__builtin_popcount(mask); if(k<4 || k>7 || k==n) continue;
        Vertices s{};unsigned j=0;for(unsigned i=0;i<n;++i)if(mask&(1u<<i))s[j++]=i;
        subsets[k].push_back(s);
    }
    std::array<Word,11> counts{}; Word total=0;
    auto record=[&](const Graph &g){
        if(n<10){
            auto it=table[n].find(key_for(g,all,n));
            if(it!=table[n].end()) {put_word(out,project(models,it->second,all,g));++counts[n];++total;return;}
        }
        for(unsigned k=4;k<=7 && k<n;++k) for(const auto &s:subsets[k]) {
            auto it=table[k].find(key_for(g,s,k));
            if(it==table[k].end() || models[it->second&65535].kept) continue;
            put_word(out,project(models,it->second,s,g));++counts[k];++total;return;
        }
        throw std::runtime_error("uncovered rooted extension at level "+std::to_string(n)+" row "+std::to_string(total));
    };
    if(n==4){
        Graph g{};for(unsigned row=0;row<4096;++row){unsigned t=row;
            for(unsigned i=0;i<4;++i)for(unsigned j=i+1;j<4;++j){g[i][j]=g[j][i]=t&3;t>>=2;}
            record(g);
        }
    }else for(const auto&m:models){
        if(!m.kept||m.n!=n-1)continue;
        Graph g=m.edges;
        for(unsigned row=0;row<(1u<<(2*m.n));++row){unsigned t=row;
            for(unsigned i=0;i<m.n;++i){g[i][m.n]=g[m.n][i]=t&3;t>>=2;}
            record(g);
        }
    }
    if(!out)throw std::runtime_error("write failed");
    std::cerr<<"covered "<<n<<" "<<total<<" [";for(unsigned k=4;k<=n;++k)std::cerr<<counts[k]<<" ";std::cerr<<"]\n";
}

int main(int argc,char** argv){
    if(argc!=4){std::cerr<<"usage: make_witnesses MODELS OUTPUT_PREFIX MAX_SITES\n";return 2;}
    try{
        auto models=read_models(argv[1]);unsigned limit=std::stoul(argv[3]);if(limit<4||limit>10)throw std::runtime_error("max sites");
        auto table=index_orbits(models,limit);
        for(unsigned n=4;n<=limit;++n)write_level(n,models,table,argv[2]);
    }catch(const std::exception &e){std::cerr<<e.what()<<"\n";return 1;}
}
