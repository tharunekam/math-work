#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>

using Mask = std::uint64_t;

struct Window {
    Mask red;
    Mask forbidden_after;
    Mask forbidden_before;
};

Window extensions(unsigned width, Mask red) {
    Mask after = 0, before = 0;
    for (Mask left = red; left; left &= left - 1) {
        unsigned x = std::countr_zero(left);
        for (Mask right = left & (left - 1); right; right &= right - 1) {
            unsigned y = std::countr_zero(right);
            int high = 2 * int(y) - int(x) - int(width);
            int low = int(width) + 2 * int(x) - int(y);
            if (0 <= high && high < int(width)) after |= Mask(1) << high;
            if (0 <= low && low < int(width)) before |= Mask(1) << low;
        }
    }
    return {red, after, before};
}

using Counts = std::array<std::vector<Window>, 24>;

void enumerate23(Counts &by_count, unsigned pos, Mask red, Mask blocked) {
    if (pos == 23) {
        by_count[std::popcount(red)].push_back(extensions(23,red));
        return;
    }
    enumerate23(by_count,pos+1,red,blocked);
    if (((blocked >> pos) & 1) != 0) return;
    Mask next = blocked;
    for (Mask v = red; v; v &= v-1) {
        unsigned r = 2*pos - std::countr_zero(v);
        if (r<23) next |= Mask(1) << r;
    }
    enumerate23(by_count,pos+1,red | (Mask(1)<<pos),next);
}

bool compatible(const Window &left, const Window &right) {
    return ((right.red & left.forbidden_after) | (left.red & right.forbidden_before)) == 0;
}

std::vector<Window> join23(const Counts &v, unsigned exact) {
    std::vector<Window> result;
    for (unsigned q=0; q<=exact; ++q) {
        for (const Window &l : v[q]) for (const Window &r : v[exact-q]) {
            if (compatible(l,r)) result.push_back(extensions(46,l.red | (r.red<<23)));
        }
    }
    return result;
}

std::uint64_t count_pairs(const std::vector<Window> &x, const std::vector<Window> &y) {
    std::uint64_t result=0;
    for (const Window &a : x) for (const Window &b : y) if (compatible(a,b)) {
        if (result==0) std::printf("first witness %llu %llu\n",(unsigned long long)a.red,(unsigned long long)b.red);
        ++result;
    }
    return result;
}

int main() {
    Counts short_sets;
    enumerate23(short_sets,0,0,0);
    for (unsigned k=0;k<24;++k) std::printf("short %u %zu\n",k,short_sets[k].size());
    auto sixteen=join23(short_sets,16), fifteen=join23(short_sets,15), fourteen=join23(short_sets,14);
    std::printf("46-cell counts 16=%zu 15=%zu 14=%zu\n",sixteen.size(),fifteen.size(),fourteen.size());
    auto p1616=count_pairs(sixteen,sixteen);
    auto p1615=count_pairs(sixteen,fifteen);
    auto p1614=count_pairs(sixteen,fourteen);
    auto p1515=count_pairs(fifteen,fifteen);
    std::printf("92-cell pairs 16+16=%llu 16+15=%llu 16+14=%llu 15+15=%llu\n",
        (unsigned long long)p1616,(unsigned long long)p1615,(unsigned long long)p1614,(unsigned long long)p1515);
    auto thirteen=join23(short_sets,13);
    std::printf("46-cell count 13=%zu\n",thirteen.size());
    auto p1613=count_pairs(sixteen,thirteen);
    auto p1514=count_pairs(fifteen,fourteen);
    std::printf("92-cell pairs 16+13=%llu 15+14=%llu\n",(unsigned long long)p1613,(unsigned long long)p1514);
    return sixteen.size()==266 && fifteen.size()==9554 && p1616==0 && p1615==0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
