// Replay the reduced 6-to-8 classifier using only projections of local
// obstructions. No per-parent witness word is read.
#define main original_witness_main
#include "make_witnesses.cpp"
#undef main
#include <bit>
#include <bitset>
#include <set>
#include <tuple>
#include <unordered_set>

using SingleBits = std::bitset<4096>;
using PairBits = std::bitset<1024>;
using Base = std::uint64_t;
using SingleTable = std::unordered_map<Base,SingleBits>;
using PairTable = std::unordered_map<Base,PairBits>;

Base old_code(const Graph &g, const std::vector<unsigned> &sites) {
    Base out = 0;
    unsigned index = 0;
    for (unsigned i = 0; i < sites.size(); ++i)
        for (unsigned j = i+1; j < sites.size(); ++j,++index)
            out |= Base(g[sites[i]][sites[j]]) << (2*index);
    return (Base(sites.size()) << 30) | out;
}

unsigned incoming(const Graph &g, unsigned n, unsigned fresh) {
    unsigned out = 0;
    for (unsigned i = 0; i < n; ++i) out |= g[i][fresh] << (2*i);
    return out;
}

Base pair_key(Base base, unsigned x, unsigned shade) {
    return ((base << 10) | x) << 2 | shade;
}

unsigned edge_key(unsigned x, unsigned y, unsigned c) {
    return (((x << 12) | y) << 2) | c;
}

struct Projection {
    std::vector<unsigned> sites;
    std::array<unsigned short,4096> profile{};
};

std::array<Projection,64> make_projections() {
    std::array<Projection,64> all;
    for (unsigned set=1;set<64;++set) {
        auto &p=all[set];
        for(unsigned i=0;i<6;++i) if(set>>i&1) p.sites.push_back(i);
        for(unsigned x=0;x<4096;++x) {
            unsigned out=0;
            for(unsigned i=0;i<p.sites.size();++i) out |= ((x>>(2*p.sites[i]))&3) << (2*i);
            p.profile[x]=out;
        }
    }
    return all;
}

void make_tables(const std::string &path, SingleTable &singles, PairTable &pairs) {
    std::ifstream file(path);
    unsigned n; Word code, witness;
    while (file>>n>>code>>witness) {
        if(n<4 || n>7) throw std::runtime_error("invalid local graph size");
        std::array<unsigned,4> palette{0,1,2,3};
        do {
            Graph g{};
            unsigned e=0;
            for(unsigned i=0;i<n;++i)for(unsigned j=i+1;j<n;++j,++e)
                g[i][j]=g[j][i]=palette[(code>>(2*e))&3];
            std::vector<unsigned> initial(n-1); std::iota(initial.begin(),initial.end(),0);
            singles[old_code(g,initial)].set(incoming(g,n-1,n-1));
            initial.pop_back();
            auto key=pair_key(old_code(g,initial),incoming(g,n-2,n-2),g[n-2][n-1]);
            pairs[key].set(incoming(g,n-2,n-1));
        } while(std::next_permutation(palette.begin(),palette.end()));
    }
    if(!file.eof())throw std::runtime_error("cannot parse obstruction table");
}

struct Recorded { std::vector<unsigned> singles; std::unordered_set<unsigned> pairs; };

#ifndef PROJECTED_PROFILES_LIBRARY
int main(int argc,char **argv) {
    if(argc!=5 && argc!=6) return 2;
    auto models=read_models(argv[1]);
    std::ifstream chosen(argv[2]), table(argv[3]);
    if(!chosen || !table) return 3;
    std::set<unsigned> excluded; unsigned root,x,y,c; char kind;
    while(chosen>>root)excluded.insert(root);
    std::vector<Recorded> known(models.size());
    while(table>>kind>>root>>x){
        if(kind=='S')known.at(root).singles.push_back(x);
        else if(kind=='P'){table>>y>>c;known.at(root).pairs.insert(edge_key(x,y,c));}
        else throw std::runtime_error("unexpected extension table tag");
    }
    SingleTable singles,usedSingle; PairTable pairs,usedPair;
    make_tables(argv[4],singles,pairs);
    const auto projections=make_projections();
    std::uint64_t roots=0,one=0,two=0,surviving=0,compatible=0;
    for(unsigned r=0;r<models.size();++r) {
        if(models[r].n!=6 || excluded.count(r))continue;
        ++roots;
        std::vector<std::tuple<unsigned,Base,const SingleBits*>> unary;
        std::vector<std::pair<unsigned,Base>> binary;
        for(unsigned s=1;s<64;++s) {
            const auto &p=projections[s];
            const auto k=p.sites.size();
            if(k<2)continue;
            auto base=old_code(models[r].edges,p.sites);
            if(k>=3){
                auto it=singles.find(base);
                if(it!=singles.end())unary.emplace_back(s,base,&it->second);
            }
            if(k<=5)binary.emplace_back(s,base);
        }
        SingleBits positives;
        for(unsigned u:known[r].singles)positives.set(u);
        for(unsigned u=0;u<4096;++u) {
            bool forbidden=false;
            for(auto [s,key,b]:unary) {
                auto projected=projections[s].profile[u];
                if((*b)[projected]){usedSingle[key].set(projected);forbidden=true;break;}
            }
            if(forbidden==positives[u])throw std::runtime_error("single projection disagrees with table");
            ++one; surviving+=!forbidden;
        }
        for(unsigned u:known[r].singles) for(unsigned shade=0;shade<4;++shade) {
            std::vector<std::tuple<unsigned,Base,const PairBits*>> active;
            for(auto [s,base]:binary) {
                Base key=pair_key(base,projections[s].profile[u],shade);
                auto it=pairs.find(key);
                if(it!=pairs.end())active.emplace_back(s,key,&it->second);
            }
            for(unsigned v:known[r].singles) {
                bool forbidden=false;
                for(auto [s,key,b]:active) {
                    auto projected=projections[s].profile[v];
                    if((*b)[projected]){usedPair[key].set(projected);forbidden=true;break;}
                }
                if(forbidden==bool(known[r].pairs.count(edge_key(u,v,shade))))
                    throw std::runtime_error("pair projection disagrees with table");
                ++two; compatible+=!forbidden;
            }
        }
    }
    std::cout<<"single local masks "<<singles.size()<<"; pair local masks "<<pairs.size()<<"\n"
             <<"roots "<<roots<<"; single assignments "<<one<<"; surviving "<<surviving<<"\n"
             <<"pair assignments "<<two<<"; compatible "<<compatible<<"\n";
    std::uint64_t oneBits=0,twoBits=0;
    for(const auto &[key,b]:usedSingle)oneBits+=b.count();
    for(const auto &[key,b]:usedPair)twoBits+=b.count();
    std::cout<<"selected single keys "<<usedSingle.size()<<"; selected positions "<<oneBits<<"\n"
             <<"selected pair keys "<<usedPair.size()<<"; selected positions "<<twoBits<<"\n";
    if(argc==6) {
        std::ofstream out(argv[5]);
        if(!out)return 4;
        std::vector<Base> keys;
        for(const auto &[key,_]:usedSingle)keys.push_back(key);
        std::sort(keys.begin(),keys.end());
        for(auto key:keys) {
            auto k=key>>30;out<<"S "<<k<<" "<<(key&((Base(1)<<30)-1));
            for(unsigned y=0;y<(1U<<(2*k));++y)if(usedSingle.at(key)[y])out<<" "<<y;
            out<<"\n";
        }
        keys.clear();
        for(const auto &[key,_]:usedPair)keys.push_back(key);
        std::sort(keys.begin(),keys.end());
        for(auto key:keys) {
            auto base=key>>12, k=base>>30;
            out<<"P "<<k<<" "<<(base&((Base(1)<<30)-1))<<" "<<((key>>2)&1023)<<" "<<(key&3);
            for(unsigned y=0;y<(1U<<(2*k));++y)if(usedPair.at(key)[y])out<<" "<<y;
            out<<"\n";
        }
        if(!out)return 5;
    }
}
#endif
