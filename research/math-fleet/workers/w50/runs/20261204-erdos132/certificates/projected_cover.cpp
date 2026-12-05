// Certify each root by unions of projected masks on its actual row domain.
#define PROJECTED_PROFILES_LIBRARY
#include "projected_profiles.cpp"
#include <sstream>

using PairDomain = std::bitset<256>;
struct LocalData { SingleTable singles; PairTable pairs; };

LocalData read_selected(const char *path) {
    std::ifstream in(path);
    LocalData data;
    std::string line;
    while(std::getline(in,line)) {
        std::istringstream row(line);
        char t; unsigned k,b,x,c,y; row>>t>>k>>b;
        Base base=(Base(k)<<30)|b;
        if(t=='S')while(row>>y)data.singles[base].set(y);
        else if(t=='P'){row>>x>>c;auto &v=data.pairs[pair_key(base,x,c)];while(row>>y)v.set(y);}
        else throw std::runtime_error("invalid stored mask");
    }
    return data;
}

template<class Bits>
std::vector<unsigned> cover(Bits desired, std::vector<std::pair<unsigned,Bits>> regions) {
    std::vector<unsigned> chosen;
    std::sort(regions.begin(),regions.end(),[](const auto &a,const auto &b){
        auto ac=a.second.count(),bc=b.second.count();
        return ac!=bc?ac>bc:a.first<b.first;
    });
    for(auto &[s,mask]:regions) {
        if((mask&desired).none())continue;
        chosen.push_back(s);desired&=~mask;
        if(!desired.any())return chosen;
    }
    if(desired.any())throw std::runtime_error("incomplete finite union");
    return chosen;
}

int main(int argc,char **argv) {
    if(argc!=6)return 2;
    auto models=read_models(argv[1]);std::ifstream blocked(argv[2]),source(argv[3]);
    auto data=read_selected(argv[4]);std::ofstream proof(argv[5]);
    if(!blocked||!source||!proof)return 3;
    unsigned id,x,y,c;char t; std::set<unsigned> excluded;
    while(blocked>>id)excluded.insert(id);
    std::vector<Recorded> table(models.size());
    while(source>>t>>id>>x){if(t=='S')table.at(id).singles.push_back(x);
        else if(t=='P'){source>>y>>c;table.at(id).pairs.insert(edge_key(x,y,c));}else return 4;}
    auto projections=make_projections();
    std::array<std::unordered_map<Base,SingleBits>,64> singleLift;
    std::array<std::unordered_set<Base>,64> usedPair;
    std::uint64_t roots=0, rowQueries=0, pairQueries=0, unaryRefs=0,pairRefs=0,allowed=0;
    for(unsigned r=0;r<models.size();++r) {
        if(models[r].n!=6||excluded.count(r))continue;
        auto &cells=table[r];std::sort(cells.singles.begin(),cells.singles.end());
        const auto &S=cells.singles;if(S.size()>256)throw std::runtime_error("domain capacity");
        std::vector<std::pair<unsigned,SingleBits>> one;
        std::vector<std::pair<unsigned,Base>> bp;
        std::array<std::unordered_map<Base,PairDomain>,64> cache;
        for(unsigned s=1;s<64;++s) {
            auto &p=projections[s]; if(p.sites.size()<2)continue;
            Base key=old_code(models[r].edges,p.sites);
            if(p.sites.size()<=5)bp.emplace_back(s,key);
            auto raw=data.singles.find(key);if(raw==data.singles.end())continue;
            auto [it,inserted]=singleLift[s].try_emplace(key);
            if(inserted)for(unsigned y=0;y<4096;++y)it->second[y]=raw->second[p.profile[y]];
            one.emplace_back(s,it->second);
        }
        SingleBits live;for(unsigned y:S)live.set(y);
        SingleBits rejected=~live;
        for(const auto &[s,b]:one)if((b&live).any())throw std::runtime_error("single intersects live");
        auto us=cover(rejected,std::move(one));unaryRefs+=us.size();++roots;rowQueries+=4096;
        proof<<"S "<<r;for(unsigned s:us)proof<<" "<<s;proof<<"\n";
        PairDomain universe;for(unsigned j=0;j<S.size();++j)universe.set(j);
        for(unsigned u:S)for(unsigned shade=0;shade<4;++shade) {
            std::vector<std::pair<unsigned,PairDomain>> regions;std::array<Base,64> keys{};
            PairDomain accepted;
            for(unsigned j=0;j<S.size();++j)if(cells.pairs.count(edge_key(u,S[j],shade)))accepted.set(j);
            for(const auto &[s,base]:bp) {
                auto &p=projections[s];Base key=pair_key(base,p.profile[u],shade);
                auto raw=data.pairs.find(key);if(raw==data.pairs.end())continue;
                auto [it,inserted]=cache[s].try_emplace(key);
                if(inserted)for(unsigned j=0;j<S.size();++j)it->second[j]=raw->second[p.profile[S[j]]];
                if((it->second&accepted).any())throw std::runtime_error("pair intersects live");
                if(it->second.any()){regions.emplace_back(s,it->second);keys[s]=key;}
            }
            auto ps=cover(universe^accepted,std::move(regions));
            for(unsigned s:ps)usedPair[s].insert(keys[s]);
            pairRefs+=ps.size();pairQueries+=S.size();allowed+=accepted.count();
            proof<<"P "<<r<<" "<<u<<" "<<shade;for(unsigned s:ps)proof<<" "<<s;proof<<"\n";
        }
    }
    std::size_t distinctS=0,distinctP=0;
    for(unsigned s=0;s<64;++s){distinctS+=singleLift[s].size();distinctP+=usedPair[s].size();}
    std::cout<<"roots "<<roots<<"; singles "<<rowQueries<<"; pairs "<<pairQueries<<"; compatible "<<allowed<<"\n"
             <<"single subset references "<<unaryRefs<<"; distinct single lifted masks "<<distinctS<<"\n"
             <<"pair subset references "<<pairRefs<<"; distinct pair lifted masks "<<distinctP<<"\n";
}
