// Coupled necessary test for two marked native hosts at a proposed weight-12 pivot.
#define W102_NATIVE_STAR_LIBRARY
#include "screen-maximal-short-native.cpp"

struct Mark {
    int host;
    int quad;
};

bool hasMarkedPoint(const Mark& mark, int projectiveIndex) {
    const auto& host = pool[mark.host];
    for (int k = 0; k < 13; ++k) {
        if (proj[host.axes[k]] == projectiveIndex) return mark.quad & (1 << k);
    }
    return false;
}

bool pairSupports(int pivot, const Mark& left, const Mark& right) {
    if (left.host == right.host) {
        return left.quad == right.quad && supports(pivot, left.host, left.quad);
    }
    const Mark fixed[] = {left, right};
    if ((pool[left.host].points & pool[right.host].points).count() > 1) return false;
    std::vector<int> wanted = anchor;
    wanted.push_back(pivot);
    for (const Mark& f : fixed) {
        for (int i = 0; i < 13; ++i)
            if (f.quad & (1 << i)) wanted.push_back(pool[f.host].axes[i]);
    }
    std::sort(wanted.begin(), wanted.end());
    wanted.erase(std::unique(wanted.begin(), wanted.end()), wanted.end());
    std::vector<int> lookup(N, -1), picked;
    for (int j = 0; j < int(wanted.size()); ++j) lookup[wanted[j]] = j;
    int needed = ((1 << wanted.size()) - 1) & ~(1 << lookup[pivot]);
    for (int h = 0; h < 2; ++h) {
        const Mark f = fixed[h];
        const auto& geometry = pool[f.host];
        int covered = 0;
        for (int i = 0; i < 13; ++i) {
            const int projective = proj[geometry.axes[i]], j = lookup[geometry.axes[i]];
            const bool meetsOther = pool[fixed[1-h].host].points[projective];
            if ((j >= 0 || meetsOther) && !(f.quad & (1 << i))) return false;
            if (j >= 0) covered |= 1 << j;
        }
        if (geometry.points[proj[pivot]]) {
            picked.push_back(f.host);
            needed &= ~covered;
        }
    }
    std::vector<std::vector<CoverChoice>> options(wanted.size());
    std::vector<int> relevant;
    for (int j = 0; j < int(wanted.size()); ++j) if (needed & (1 << j)) {
        const auto& incident = byAxis[wanted[j]];
        relevant.insert(relevant.end(), incident.begin(), incident.end());
    }
    std::sort(relevant.begin(), relevant.end());
    relevant.erase(std::unique(relevant.begin(), relevant.end()), relevant.end());
    for (int id : relevant) {
        if (id == left.host || id == right.host) continue;
        const auto& trial = pool[id];
        bool compatible = true;
        for (const Mark& f : fixed) {
            const auto intersection = trial.points & pool[f.host].points;
            if (intersection.count() > 1) { compatible = false; break; }
            if (!intersection.any()) continue;
            bool marked = false;
            for (const int axis : trial.axes) {
                if (intersection[proj[axis]] && hasMarkedPoint(f, proj[axis])) marked = true;
            }
            if (!marked) { compatible = false; break; }
        }
        if (!compatible) continue;
        int required = 0, covered = 0;
        for (int i = 0; i < 13; ++i) {
            int j = lookup[trial.axes[i]];
            if (j >= 0) { required |= 1 << i; covered |= 1 << j; }
        }
        if (!std::any_of(trial.masks.begin(), trial.masks.end(),
            [&](int mask) { return (mask & required) == required; })) continue;
        for (int j = 0; j < int(wanted.size()); ++j)
            if ((needed & covered) & (1 << j)) options[j].push_back({id, covered});
    }
    return extendPencil(needed, options, picked);
}

int main(int argc, char** argv) {
    if (argc != 9) throw std::runtime_error("expected census inputs plus pivot ID and output-file prefix");
    if (frozenJointCensus(7, argv)) return 1;
    const int pivot = std::stoi(argv[7]);
    if (pivot < 1 || pivot >= N || rep[pivot] != pivot) throw std::runtime_error("invalid pivot");
    NativeDomains groups;
    AxisHosts hostsAt;
    collectFrozenNativeGeometry(groups, hostsAt);
    setPencilPivot(pivot, hostsAt);
    const std::string prefix = argv[8];
    std::ofstream marks(prefix + "-marks.tsv");
    std::ofstream summary(prefix + "-groups.tsv");
    marks << "pivot\tgroup\tgeometry\tquad_mask\tphase_one\tphase_two\n";
    summary << "pivot\tbase_group\tgroup\tgeometries\tfirst_kept\tpair_witness\tpair_unknown\tpair_rejected\n";
    std::map<int, std::vector<Mark>> remaining;
    std::map<std::pair<int,int>, bool> firstUnknown;
    std::map<int,int> firstGeometryCount;
    int baseGroup = -1, smallest = 2000000;
    for (const auto& [group, domain] : groups) {
        std::set<int> ids;
        for (int id : domain) for (int quad : pool[id].masks) {
            remainingNodes = 3000;
            budgetReached = false;
            if (supports(pivot,id,quad) || budgetReached) {
                ids.insert(id);
                remaining[group].push_back({id,quad});
                firstUnknown[{id,quad}] = budgetReached;
            }
        }
        firstGeometryCount[group] = int(ids.size());
        if (int(ids.size()) < smallest) { smallest = int(ids.size()); baseGroup = group; }
    }
    for (const auto& [group, domain] : groups) {
        std::set<int> accepted, unknown;
        for (const Mark& trial : remaining[group]) {
            bool ok = false;
            remainingNodes = 5000;
            budgetReached = false;
            for (const Mark& base : remaining[baseGroup]) {
                if (pairSupports(pivot,base,trial)) { ok = true; break; }
                if (budgetReached) break;
            }
            if (ok) accepted.insert(trial.host);
            else if (budgetReached) unknown.insert(trial.host);
            marks << pivot << '\t' << group << '\t' << trial.host << '\t' << trial.quad << '\t'
                  << (firstUnknown.at({trial.host,trial.quad}) ? "unknown" : "witness") << '\t'
                  << (ok ? "witness" : (budgetReached ? "unknown" : "rejected")) << '\n';
        }
        for (int id : accepted) unknown.erase(id);
        const int rejected = int(domain.size()) - int(accepted.size()) - int(unknown.size());
        summary << pivot << '\t' << baseGroup << '\t' << group << '\t' << domain.size() << '\t'
                << firstGeometryCount.at(group) << '\t' << accepted.size() << '\t'
                << unknown.size() << '\t' << rejected << '\n';
    }
    if (!marks || !summary) throw std::runtime_error("census output failed");
}
