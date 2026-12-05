#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Row = std::vector<unsigned>;
struct Totals { uint64_t hints{}, candidates{}, literals{}, peak{}; };

int main() {
    unsigned base, count, alphabet;
    std::cin >> base >> count >> alphabet;
    std::vector<Row> db(count), occurrences(alphabet);
    Row units;
    for (unsigned j = 0; j < count; ++j) {
        unsigned size; std::cin >> size; db[j].resize(size);
        for (unsigned& lit : db[j]) { std::cin >> lit; assert(lit < alphabet); occurrences[lit].push_back(j); }
        if (size <= 1) units.push_back(j);
    }
    assert(std::cin && db.back().empty());
    Totals totals;
    for (unsigned i = base; i < count; ++i) {
        std::vector<bool> mask(alphabet, false); Row queue, used;
        auto append_prior = [&](const Row& values) {
            queue.insert(queue.end(), values.begin(), std::lower_bound(values.begin(), values.end(), i));
        };
        for (auto it = db[i].rbegin(); it != db[i].rend(); ++it) { mask[*it] = true; append_prior(occurrences[*it]); }
        append_prior(units);
        bool contradiction = false; unsigned visits = 0;
        while (!queue.empty()) {
            const unsigned j = queue.back(); queue.pop_back(); ++visits;
            unsigned free = 0, last = 0;
            for (auto lit : db[j]) { ++totals.literals; if (!mask[lit]) { last=lit; if (++free==2) break; } }
            if (free==0) { used.push_back(j); contradiction=true; break; }
            if (free==1 && !mask[last^1]) { mask[last^1]=true; used.push_back(j); append_prior(occurrences[last^1]); }
        }
        if (!contradiction) { std::cerr << "Failed at row " << i << '\n'; return 1; }
        std::fill(mask.begin(), mask.end(), false); for (auto lit:db[i]) mask[lit]=true;
        for (size_t z=0; z<used.size(); ++z) {
            const auto j=used[z]; assert(j<i); unsigned free=0, last=0;
            for (auto lit:db[j]) { assert(!mask[lit^1]); if (!mask[lit]) {last=lit; ++free;} }
            assert(free==(z+1<used.size()?1u:0u)); if(free) mask[last^1]=true;
        }
        totals.hints+=used.size();totals.candidates+=visits;totals.peak=std::max<uint64_t>(totals.peak,visits);
    }
    std::cout << "{\"all_rows_replayed\":" << count-base << ",\"strict_hint_references\":" << totals.hints
              << ",\"candidate_clause_visits\":" << totals.candidates << ",\"candidate_literal_visits\":" << totals.literals
              << ",\"maximum_row_visits\":" << totals.peak << ",\"ends_in_empty_clause\":true}\n";
}
