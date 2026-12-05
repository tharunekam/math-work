// Find a smaller six-site base by deleting one old site from a seven-site extension.
#define main full_witness_program
#include "make_witnesses.cpp"
#undef main
#include <set>

using Query = std::pair<unsigned,unsigned>;

struct SixIndex {
    std::vector<std::uint32_t> keys;
    std::vector<Word> maps;

    std::size_t position(std::uint32_t key) const {
        const auto it = std::lower_bound(keys.begin(), keys.end(), key);
        return it != keys.end() && *it == key ? it - keys.begin() : keys.size();
    }

    void build(const std::vector<Model>& models) {
        std::sort(keys.begin(), keys.end());
        keys.erase(std::unique(keys.begin(), keys.end()), keys.end());
        maps.resize(keys.size());
        for (unsigned id = 0; id < models.size(); ++id) {
            const auto& m = models[id];
            if (m.n != 6) continue;
            Vertices perm{};
            std::iota(perm.begin(), perm.end(), 0);
            do {
                const auto idx = position(static_cast<std::uint32_t>(key_for(m.edges,perm,6)));
                if (idx == keys.size()) continue;
                if (maps[idx]) {
                    if ((maps[idx] & 65535) != id) throw std::runtime_error("distinct orbits at a single key");
                    continue;
                }
                Word mapping = id;
                for (unsigned i = 0; i < 6; ++i) mapping |= Word(i) << (16 + 4*perm[i]);
                maps[idx] = mapping;
            } while (std::next_permutation(perm.begin(), perm.begin()+6));
        }
    }
};

template<typename Fn> void six_subsets(const std::vector<Model>& models, Query query, const Fn& visit) {
    const auto [root, x] = query;
    Graph g = models[root].edges;
    for (unsigned i = 0; i < 6; ++i) g[i][6] = g[6][i] = (x >> (2*i)) & 3u;
    for (unsigned omit = 0; omit < 6; ++omit) {
        Vertices subset{};
        unsigned k = 0;
        for (unsigned i = 0; i < 7; ++i) if (i != omit) subset[k++] = i;
        visit(static_cast<std::uint32_t>(key_for(g,subset,6)), subset, g);
    }
}

#ifndef W50_SIX_INDEX_ONLY
int main(int argc, char** argv) {
    if (argc != 4) return 2;
    const auto models = read_models(argv[1]);
    std::ifstream exclusions(argv[2]);
    std::set<unsigned> excluded;
    for (unsigned r; exclusions >> r;) excluded.insert(r);
    if (excluded.size() != 256) throw std::runtime_error("expected 256 certified obstruction indices");
    std::vector<Query> singles;
    std::vector<std::array<unsigned,3>> edges;
    char stage;
    unsigned root, x;
    while (std::cin >> stage >> root >> x) {
        if (root >= models.size() || models[root].n != 6 || x >= 4096) throw std::runtime_error("invalid row");
        if (stage == 'S') singles.emplace_back(root,x);
        else if (stage == 'P') {
            unsigned y, c;
            if (!(std::cin >> y >> c) || y >= 4096 || c >= 4) throw std::runtime_error("invalid pair record");
            edges.push_back({root,x,y});
        } else throw std::runtime_error("invalid row stage");
    }
    if (!std::cin.eof()) throw std::runtime_error("invalid final record");
    SixIndex index;
    index.keys.reserve(singles.size()*6);
    for (const auto& q: singles)
        six_subsets(models,q,[&](auto key,const auto&,const auto&) { index.keys.push_back(key); });
    index.build(models);
    std::cerr << "indexed " << index.keys.size() << " actually queried six-site signatures\n";

    std::ofstream report(argv[3]);
    if (!report) throw std::runtime_error("could not open witness table");
    // Store one bit per seven-site record so input order cannot affect pair counts.
    std::vector<std::array<Word,64>> retained(models.size());
    std::vector<unsigned> rawCounts(models.size()), minCounts(models.size());
    Word lowered = 0, blocked = 0;
    for (const auto& q : singles) {
        const auto [r, profile] = q;
        ++rawCounts[r];
        unsigned best = r;
        Word witness = 0;
        six_subsets(models,q,[&](auto key,const auto& subset,const auto& g) {
            const Word ref = index.maps[index.position(key)];
            if (!ref || excluded.count(best)) return;
            const unsigned id = ref & 65535;
            if (id < best || excluded.count(id)) {
                best = id;
                witness = project(models,ref,subset,g);
            }
        });
        if (witness) {
            const bool bad = excluded.count(best);
            if (bad) ++blocked; else ++lowered;
            report << r << ' ' << profile << ' ' << (bad ? 'B' : 'D') << ' ' << best << ' ' << witness << '\n';
        } else {
            retained[r][profile/64] |= Word(1) << (profile%64);
            ++minCounts[r];
            report << r << ' ' << profile << " K\n";
        }
    }
    if (!report) throw std::runtime_error("incomplete witness table");
    Word compatible = 0, fullDomain = 0, minimalDomain = 0;
    for (const auto& e : edges) {
        const auto& bits = retained[e[0]];
        if (((bits[e[1]/64] >> (e[1]%64)) & 1) && ((bits[e[2]/64] >> (e[2]%64)) & 1)) ++compatible;
    }
    for (unsigned i = 0; i < models.size(); ++i) {
        fullDomain += 4ull*rawCounts[i]*rawCounts[i];
        minimalDomain += 4ull*minCounts[i]*minCounts[i];
    }
    const auto active = std::count_if(minCounts.begin(), minCounts.end(), [](unsigned n){return n>0;});
    std::cout << "positive singles " << singles.size() << "; lower root " << lowered << "; directly excluded " << blocked
              << "; minimal " << singles.size()-lowered-blocked << "; roots with minimal single " << active << '\n'
              << "restricted coloured pair domain " << minimalDomain << " of " << fullDomain
              << "; compatible ordered edges " << compatible << " of " << edges.size() << '\n';
}
#endif
