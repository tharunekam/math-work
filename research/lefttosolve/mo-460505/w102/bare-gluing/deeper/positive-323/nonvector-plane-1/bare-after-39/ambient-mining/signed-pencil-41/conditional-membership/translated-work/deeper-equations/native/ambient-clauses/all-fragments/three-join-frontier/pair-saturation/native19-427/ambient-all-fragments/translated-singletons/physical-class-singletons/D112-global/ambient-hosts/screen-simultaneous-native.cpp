// Enforce all singleton native geometries, their marked shorts, and one common pivot pencil.
#define W102_NATIVE_STAR_LIBRARY
#include "screen-maximal-short-native.cpp"

struct Mark {
    int host, quad;
    bool operator<(const Mark& other) const {
        return std::tie(host, quad) < std::tie(other.host, other.quad);
    }
};

enum Outcome { rejected, supported, unresolved };

Outcome commonPencil(int pivot, const std::map<int,int>& fixed) {
    std::set<int> shorts(anchor.begin(), anchor.end());
    shorts.insert(pivot);
    for (const auto& [id, quad] : fixed)
        for (int i = 0; i < 13; ++i)
            if (quad & (1 << i)) shorts.insert(pool[id].axes[i]);
    for (int x : shorts) for (int y : shorts) if (x < y) {
        if (shorts.count(rep[sumv[x][y]]) || shorts.count(rep[sumv[x][negv[y]]]))
            return rejected;
    }
    std::vector<int> wanted(shorts.begin(), shorts.end());
    if (wanted.size() >= 31) throw std::runtime_error("short list exceeds exact cover mask");
    std::vector<int> index(N,-1);
    for (int j = 0; j < int(wanted.size()); ++j) index[wanted[j]] = j;
    int need = ((1 << wanted.size()) - 1) & ~(1 << index[pivot]);
    std::vector<int> picked;
    for (const auto& [id, quad] : fixed) {
        const auto& g = pool[id];
        int cover = 0;
        for (int k = 0; k < 13; ++k) if (index[g.axes[k]] >= 0) {
            if (!(quad & (1 << k))) return rejected;
            cover |= 1 << index[g.axes[k]];
        }
        for (const auto& [other, unused] : fixed) if (other < id) {
            const auto common = g.points & pool[other].points;
            if (common.count() > 1) return rejected;
            if (common.any()) {
                bool marked = false;
                for (int k = 0; k < 13; ++k)
                    if ((quad & (1 << k)) && common[proj[g.axes[k]]]) marked = true;
                if (!marked) return rejected;
            }
        }
        if (g.points[proj[pivot]]) { need &= ~cover; picked.push_back(id); }
    }
    std::set<int> relevant;
    for (int j = 0; j < int(wanted.size()); ++j) if (need & (1 << j))
        relevant.insert(byAxis[wanted[j]].begin(), byAxis[wanted[j]].end());
    std::vector<std::vector<CoverChoice>> options(wanted.size());
    for (int id : relevant) {
        if (fixed.count(id)) continue;
        const auto& g = pool[id];
        bool good = true;
        for (const auto& [f, quad] : fixed) {
            auto common = pool[f].points & g.points;
            if (common.count() > 1) { good=false; break; }
            if (!common.any()) continue;
            bool onShort=false;
            for (int k=0;k<13;++k)
                if ((quad & (1<<k)) && common[proj[pool[f].axes[k]]]) onShort=true;
            if (!onShort) { good=false; break; }
        }
        if (!good) continue;
        int required=0, cover=0;
        for (int k=0; k<13; ++k) {
            int j=index[g.axes[k]];
            if (j>=0) { required |= 1<<k; cover |= 1<<j; }
        }
        if (!std::any_of(g.masks.begin(),g.masks.end(),[&](int q){return (q&required)==required;}))
            continue;
        for (int j=0; j<int(wanted.size()); ++j)
            if ((need&cover)&(1<<j)) options[j].push_back({id,cover});
    }
    remainingNodes=5000;
    budgetReached=false;
    if (extendPencil(need,options,picked)) return supported;
    return budgetReached ? unresolved : rejected;
}

int main(int argc, char** argv) {
    if (argc!=10) throw std::runtime_error("expected frozen inputs, pivot, pair-mark TSV, output TSV");
    if (frozenJointCensus(7,argv)) return 1;
    NativeDomains groups;
    AxisHosts onAxis;
    collectFrozenNativeGeometry(groups,onAxis);
    int pivot=std::stoi(argv[7]);
    setPencilPivot(pivot,onAxis);
    std::ifstream input(argv[8]);
    std::string row; std::getline(input,row);
    if (row != "pivot\tgroup\tgeometry\tquad_mask\tphase_one\tphase_two") throw std::runtime_error("wrong source header");
    std::map<int,std::set<Mark>> allowed;
    std::map<int,std::set<int>> geometry;
    while (std::getline(input,row)) {
        std::istringstream line(row);
        int p,g,h,q; std::string first,second;
        if (!(line>>p>>g>>h>>q>>first>>second) || p!=pivot || !groups.count(g))
            throw std::runtime_error("source pivot/group mismatch");
        if (second=="rejected") continue;
        if ((second!="witness" && second!="unknown") || (first!="witness" && first!="unknown"))
            throw std::runtime_error("invalid source status");
        const auto& raw=groups.at(g);
        if (std::find(raw.begin(),raw.end(),h)==raw.end() ||
            std::find(pool[h].masks.begin(),pool[h].masks.end(),q)==pool[h].masks.end())
            throw std::runtime_error("source mark outside frozen catalogue");
        allowed[g].insert({h,q});
        geometry[g].insert(h);
    }
    if (!input.eof() || allowed.size()!=groups.size()) throw std::runtime_error("incomplete source groups");
    std::vector<std::map<int,int>> assignments(1);
    for (const auto& [g,ids] : geometry) if (ids.size()==1) {
        std::vector<std::map<int,int>> next;
        for (const auto& f : assignments) for (const Mark& mark : allowed[g]) {
            auto u=f;
            if (u.count(mark.host) && u.at(mark.host)!=mark.quad) continue;
            u[mark.host]=mark.quad;
            next.push_back(std::move(u));
        }
        assignments=std::move(next);
        if (assignments.size()>2000) throw std::runtime_error("singleton product exceeds this pilot");
    }
    std::map<std::map<int,int>, Outcome> memo;
    auto evaluate=[&](const std::map<int,int>& f) {
        auto it=memo.find(f);
        if (it!=memo.end()) return it->second;
        return memo.emplace(f,commonPencil(pivot,f)).first->second;
    };
    std::vector<std::map<int,int>> bases;
    for (const auto& f : assignments) if (evaluate(f)!=rejected) bases.push_back(f);
    std::cerr<<"singleton_assignments="<<assignments.size()<<" retained="<<bases.size()<<'\n';
    std::ofstream output(argv[9]);
    output<<"pivot\tgroup\thost\tquad\tresult\n";
    for (const auto& [g, candidates] : allowed) for (const Mark& mark : candidates) {
        Outcome verdict=rejected;
        for (const auto& f : bases) {
            if (f.count(mark.host) && f.at(mark.host)!=mark.quad) continue;
            auto u=f; u[mark.host]=mark.quad;
            Outcome value=evaluate(u);
            if (value==supported) { verdict=supported; break; }
            if (value==unresolved) verdict=unresolved;
        }
        const char* status=verdict==supported?"witness":verdict==unresolved?"unknown":"rejected";
        output<<pivot<<'\t'<<g<<'\t'<<mark.host<<'\t'<<mark.quad<<'\t'<<status<<'\n';
    }
    if (!output) throw std::runtime_error("incomplete write");
}
