#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>

using Mask = std::uint32_t;
using Template = std::array<int, 3>;

static Mask point(int i) { return Mask{1} << i; }
static int size(Mask s) { return __builtin_popcount(s); }

class SectionCheck {
    bool fixed_line;
    int point_count;
    std::set<Mask> lines;
    std::vector<int> parent;
    std::vector<Mask> hull;
    std::map<Mask, int> owner;

    int root(int i) {
        if (parent[i] != i) parent[i] = root(parent[i]);
        return parent[i];
    }

    bool overfull(Mask s) const {
        const int bound = fixed_line && (s & point(22)) ? 3 : 4;
        return size(s & 2047u) > bound || size((s >> 11) & 2047u) > bound;
    }

    bool count_allowed(Mask s) const {
        for (Mask t = s; t; t = (t-1)&s) {
            const int k = size(t);
            if (k < 7) continue;
            int count = 0;
            for (auto l : lines) count += (t&l)==l;
            if (count > 26-6*k+k*(k-1)/2) return false;
        }
        return true;
    }

    bool process(Mask seed) {
        if (lines.count(seed) || owner.count(seed)) return true;
        int n = static_cast<int>(hull.size());
        parent.push_back(n);
        hull.push_back(0);
        Mask s = seed, previous;
        do {
            previous = s;
            for (auto l : lines) if (size(l&s)>=2) s |= l;
            if (overfull(s)) return false;
            std::vector<int> members;
            for (int i=0; i<point_count; ++i) if (s&point(i)) members.push_back(i);
            for (unsigned i=0; i<members.size(); ++i)
                for (unsigned j=0; j<i; ++j) for (unsigned k=0; k<j; ++k) {
                    Mask t = point(members[i])|point(members[j])|point(members[k]);
                    if (lines.count(t)) continue;
                    auto result = owner.emplace(t, n);
                    if (result.second) continue;
                    int other = root(result.first->second);
                    if (other != n) {
                        s |= hull[other];
                        parent[other]=n;
                    }
                }
            if (overfull(s)) return false;
        } while (s!=previous);
        if (!count_allowed(s)) return false;
        hull[n]=s;
        return true;
    }

public:
    SectionCheck(const std::vector<Template>& family, int mate_shift)
      : fixed_line(mate_shift>=0), point_count(22+fixed_line) {
        for (auto [a,d,t] : family) for (int m=0;m<11;++m)
            lines.insert(point(11*a+(m+11-d)%11)|point(11*a+(m+d)%11)|
                         point(11*(1-a)+(m+t)%11));
        if (fixed_line) for (int i=0;i<11;++i)
            lines.insert(point(22)|point(i)|point(11+(i+mate_shift)%11));
    }

    bool passes() {
        std::set<Mask> pairs;
        for (auto l : lines) for (int i=0;i<point_count;++i)
            if (l&point(i)) for (int j=0;j<i;++j) if (l&point(j))
                if (!pairs.insert(point(i)|point(j)).second) return false;
        for (int i=0;i<point_count;++i) for (int j=0;j<i;++j)
            for (int k=0;k<j;++k)
                if (!process(point(i)|point(j)|point(k))) return false;
        return true;
    }
};

int main() {
    std::map<Template,int> counts;
    int n;
    while (std::cin>>n) {
        std::vector<Template> family(n);
        int a=0;
        for (auto& t : family) {
            std::cin>>t[0]>>t[1]>>t[2];
            a+=t[0];
        }
        int b=n-a;
        if (a>b) std::swap(a,b);
        if (!SectionCheck(family,-1).passes()) continue;
        ++counts[{0,a,b}];
        for (int shift=0;shift<11;++shift) if (SectionCheck(family,shift).passes()) {
            ++counts[{1,a,b}];
            break;
        }
    }
    for (const auto& entry : counts) {
        const auto [mate,a,b] = entry.first;
        std::cout<<(mate?"mate":"unrestricted")<<" "<<a<<" "<<b<<" "<<entry.second<<"\n";
    }
}
