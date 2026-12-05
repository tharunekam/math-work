// Select a rank on six-site roots minimizing the maximum residual one-site degree.
#define W50_SIX_INDEX_ONLY
#include "reroot_six_profiles.cpp"
#include <map>
#include <limits>

using Family = std::vector<unsigned>;

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    const auto models = read_models(argv[1]);
    std::ifstream exclusions(argv[2]);
    std::set<unsigned> excluded;
    for (unsigned id; exclusions >> id;) excluded.insert(id);
    if (excluded.size()!=256) throw std::runtime_error("invalid exclusion set");

    std::vector<Query> singles;
    char tag;
    unsigned root,profile;
    while (std::cin >> tag >> root >> profile) {
        if (models.at(root).n!=6 || profile>=4096) throw std::runtime_error("invalid profile record");
        if (tag=='S') singles.emplace_back(root,profile);
        else if (tag=='P') {
            unsigned y,c;
            if (!(std::cin >> y >> c) || y>=4096 || c>=4) throw std::runtime_error("invalid pair record");
        } else throw std::runtime_error("invalid record tag");
    }
    if (!std::cin.eof()) throw std::runtime_error("truncated input");

    SixIndex index;
    for (const auto& q: singles)
        six_subsets(models,q,[&](auto key,const auto&,const auto&) { index.keys.push_back(key); });
    index.build(models);
    std::map<Family,std::map<unsigned,unsigned>> weights;
    for (const auto& q: singles) {
        Family owners{q.first};
        six_subsets(models,q,[&](auto key,const auto&,const auto&) {
            const auto witness=index.maps.at(index.position(key));
            if (!witness) return;
            const unsigned id=witness&65535;
            if (excluded.count(id)) throw std::runtime_error("admissible profile meets excluded root");
            owners.push_back(id);
        });
        std::sort(owners.begin(),owners.end());
        owners.erase(std::unique(owners.begin(),owners.end()),owners.end());
        ++weights[owners][q.first];
    }

    using Counts=std::vector<std::pair<unsigned,unsigned>>;
    std::vector<Counts> families;
    std::vector<std::vector<unsigned>> incident(models.size());
    std::vector<unsigned> degrees(models.size()), rank(models.size(),std::numeric_limits<unsigned>::max());
    for (const auto& [members,counts]: weights) {
        Counts values;
        for (auto r: members) {
            auto w=counts.at(r);
            incident[r].push_back(families.size());
            degrees[r]+=w;
            values.emplace_back(r,w);
        }
        families.push_back(std::move(values));
    }
    std::vector<bool> removed(families.size());
    std::set<std::pair<unsigned,unsigned>> pending;
    for (unsigned r=0;r<models.size();++r)
        if (models[r].n==6 && !excluded.count(r)) pending.emplace(degrees[r],r);
    std::ofstream order(argv[3]);
    unsigned sequence=0,peak=0;
    std::uint64_t pair_domain=0;
    while (!pending.empty()) {
        auto [load,r]=*pending.begin();
        pending.erase(pending.begin());
        order<<r<<'\n';
        rank[r]=sequence++;
        peak=std::max(peak,load);
        pair_domain+=4ULL*load*load;
        for (auto f: incident[r]) {
            if (removed[f]) continue;
            removed[f]=true;
            for (auto [owner,w]: families[f]) {
                if (owner==r) continue;
                if (!pending.erase({degrees[owner],owner})) throw std::runtime_error("untracked live family");
                degrees[owner]-=w;
                pending.emplace(degrees[owner],owner);
            }
        }
    }
    std::ofstream records(argv[4]);
    std::uint64_t kept=0;
    for (const auto& q: singles) {
        unsigned best=q.first;
        Word word=0;
        six_subsets(models,q,[&](auto key,const auto& subset,const auto& graph) {
            const auto ref=index.maps.at(index.position(key));
            if (ref && rank[ref&65535]<rank[best]) {
                best=ref&65535;
                word=project(models,ref,subset,graph);
            }
        });
        records<<q.first<<' '<<q.second;
        if (word) records<<" D "<<best<<' '<<word<<'\n';
        else { records<<" K\n"; ++kept; }
    }
    if (!order || !records) throw std::runtime_error("incomplete rank evidence");
    std::cout<<sequence<<" ranked roots, "<<families.size()<<" distinct sets of possible bases, "
             <<kept<<" retained profiles, maximum "<<peak
             <<", "<<pair_domain<<" ordered coloured pair assignments\n";
}
