#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Rows = std::vector<unsigned>;
struct Column {
    unsigned width;
    std::vector<unsigned> labels;
};
struct Census {
    std::vector<Column> columns;
    unsigned wildcards = 0;
    Rows chosen;
    uint64_t nodes = 0, cuts = 0;
    bool cover(const Rows& rows, const Rows& ids) {
        ++nodes;
        const auto n = rows.size();
        if (n <= wildcards) return true;
        if (ids.empty()) return false;
        std::vector<Rows> mapped, accepted, histogram;
        for (unsigned id : ids) {
            Rows labels;
            labels.reserve(n);
            for (unsigned row : rows) labels.push_back(columns[id].labels[row]);
            mapped.push_back(std::move(labels));
            accepted.emplace_back(columns[id].width, 1);
            histogram.emplace_back(columns[id].width, 0);
        }
        Rows weight(n, 256), load(n), freeRows(n), peak(ids.size());
        std::iota(freeRows.begin(), freeRows.end(), 0);
        for (unsigned round = 0; round < 32; ++round) {
            const uint64_t total = std::accumulate(weight.begin(), weight.end(), uint64_t(0));
            std::fill(load.begin(), load.end(), 0);
            uint64_t bound = 0;
            if (wildcards) {
                std::nth_element(freeRows.begin(), freeRows.begin()+wildcards, freeRows.end(),
                    [&](unsigned x, unsigned y) { return weight[x] != weight[y] ? weight[x] > weight[y] : x < y; });
                for (unsigned i = 0; i < wildcards; ++i) {
                    bound += weight[freeRows[i]];
                    ++load[freeRows[i]];
                }
            }
            for (size_t j = 0; j < ids.size(); ++j) {
                auto& hist = histogram[j];
                std::fill(hist.begin(), hist.end(), 0);
                for (size_t r = 0; r < n; ++r) hist[mapped[j][r]] += weight[r];
                unsigned label = hist.size();
                for (unsigned x = 0; x < hist.size(); ++x) {
                    if (accepted[j][x] && (label == hist.size() || hist[x] > hist[label])) label = x;
                }
                if (label == hist.size()) { ++cuts; return false; }
                peak[j] = hist[label];
                bound += peak[j];
                for (size_t r = 0; r < n; ++r) load[r] += mapped[j][r] == label;
            }
            if (bound < total) { ++cuts; return false; }
            for (size_t j = 0; j < ids.size(); ++j) {
                for (size_t x = 0; x < histogram[j].size(); ++x) {
                    if (bound - peak[j] + histogram[j][x] < total) accepted[j][x] = 0;
                }
            }
            if (round == 31 || (round == 0 && bound > 2*total)) break;
            for (size_t r = 0; r < n; ++r) {
                if (!load[r]) weight[r] = std::min(4096u, weight[r]+std::max(1u,weight[r]/4));
                else if (load[r] > 1) weight[r] = std::max(4u,4*weight[r]/(3+load[r]));
            }
        }
        size_t pivot = 0;
        unsigned fewest = UINT32_MAX;
        for (size_t j = 0; j < ids.size(); ++j) {
            unsigned count = 0;
            for (size_t x = 0; x < histogram[j].size(); ++x)
                count += accepted[j][x] && histogram[j][x];
            if (count == 0 && std::none_of(accepted[j].begin(),accepted[j].end(),[](unsigned v){return v!=0;})) {
                ++cuts;
                return false;
            }
            if (count == 0) count = 1;
            if (count < fewest || (count == fewest && peak[j] > peak[pivot])) { pivot=j; fewest=count; }
        }
        Rows options;
        for (unsigned x = 0; x < histogram[pivot].size(); ++x)
            if (accepted[pivot][x] && histogram[pivot][x]) options.push_back(x);
        if (options.empty()) {
            auto at = std::find(accepted[pivot].begin(), accepted[pivot].end(), 1);
            if (at == accepted[pivot].end()) { ++cuts; return false; }
            options.push_back(at-accepted[pivot].begin());
        }
        std::sort(options.begin(),options.end(),[&](unsigned x,unsigned y){return histogram[pivot][x]>histogram[pivot][y];});
        Rows nextIds=ids;
        nextIds.erase(nextIds.begin()+pivot);
        for (unsigned choice : options) {
            Rows rest;
            for (size_t r = 0; r < n; ++r) if (mapped[pivot][r] != choice) rest.push_back(rows[r]);
            if (cover(rest,nextIds)) {
                chosen[ids[pivot]]=choice;
                return true;
            }
        }
        return false;
    }
};
int main() {
    unsigned n,k,w;
    if (!(std::cin >> n >> k >> w) || !n || n>30000 || k>300 || w>n) return 2;
    Census search;
    search.wildcards=w;
    search.chosen.assign(k,0);
    for (unsigned j=0;j<k;++j) {
        unsigned width;
        if (!(std::cin>>width) || !width || width>n) return 2;
        Column c{width,Rows(n)};
        for (auto& label:c.labels) if (!(std::cin>>label) || label>=width) return 2;
        search.columns.push_back(std::move(c));
    }
    Rows rows(n),ids(k);
    std::iota(rows.begin(),rows.end(),0);
    std::iota(ids.begin(),ids.end(),0);
    const bool possible=search.cover(rows,ids);
    std::cout<<"{\"feasible\":"<<(possible?"true":"false")<<",\"nodes\":"<<search.nodes<<",\"cuts\":"<<search.cuts;
    if (possible) {
        std::cout<<",\"choices\":[";
        for (size_t i=0;i<search.chosen.size();++i) {
            if (i) std::cout<<",";
            std::cout<<search.chosen[i];
        }
        std::cout<<"]";
    }
    std::cout<<"}\n";
}
