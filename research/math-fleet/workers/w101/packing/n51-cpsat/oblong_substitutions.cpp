#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>

using Mask = std::uint64_t;

struct Box {
    int k, x, y, w, h;
};

struct Search {
    int width, height;
    unsigned long long nodes = 0, budget;
    bool cutoff = false;
    std::array<int, 53> floor{};
    std::vector<Box> path;
    std::set<Mask> solutions;

    Search(int k, unsigned long long cap) : width(k), height(k + 1), budget(cap) {}

    static int index(Mask m) { return __builtin_ctzll(m) + 1; }
    static Mask bit(int k) { return Mask(1) << (k - 1); }

    // On a skyline the union of all positions of a w-by-h rectangle has a
    // bottom envelope. Every column above that envelope is covered, since
    // any valid position may slide vertically to the fixed ceiling.
    void footprint(int w, int h, std::array<int, 53>& envelope) const {
        if (w > width || h > height) return;
        std::array<int, 53> highest{}, queue{};
        int begin = 0, end = 0;
        for (int i = 0; i < width; ++i) {
            while (begin < end && floor[queue[end - 1]] <= floor[i]) --end;
            queue[end++] = i;
            while (queue[begin] <= i - w) ++begin;
            if (i + 1 >= w) {
                int low = floor[queue[begin]];
                highest[i + 1 - w] = low + h <= height ? low : height;
            }
        }
        begin = end = 0;
        for (int i = 0; i < width; ++i) {
            if (i + w <= width) {
                while (begin < end && highest[queue[end - 1]] >= highest[i]) --end;
                queue[end++] = i;
            }
            while (begin < end && queue[begin] + w <= i) ++begin;
            if (begin < end) envelope[i] = std::min(envelope[i], highest[queue[begin]]);
        }
    }

    bool necessary(Mask inventory, int freeArea, std::bitset<54>& spans) const {
        std::bitset<1400> areas;
        areas.set(0);
        spans.set(0);
        int availableArea = 0;
        int number = 0;
        for (Mask m = inventory; m; m &= m - 1) {
            int k = index(m);
            if (availableArea < freeArea && (number < 3 || number % 3 == 0)) {
                std::array<int, 53> envelope;
                envelope.fill(height);
                footprint(k, k + 1, envelope);
                footprint(k + 1, k, envelope);
                int needsSmaller = 0;
                for (int x = 0; x < width; ++x) needsSmaller += envelope[x] - floor[x];
                if (needsSmaller > availableArea) return false;
            }
            areas |= areas << (k * (k + 1) / 2);
            spans |= (spans << k) | (spans << (k + 1));
            availableArea += k * (k + 1);
            ++number;
        }
        if (!areas[freeArea / 2]) return false;
        for (int x = 0; x < width; ++x) if (!spans[height - floor[x]]) return false;
        std::array<bool, 54> level{};
        for (int x = 0; x < width; ++x) {
            if (level[floor[x]] || floor[x] == height) continue;
            level[floor[x]] = true;
            std::bitset<54> sums;
            sums.set(0);
            int run = 0;
            for (int j = 0; j <= width; ++j) {
                if (j < width && floor[j] <= floor[x]) {
                    ++run;
                } else if (run) {
                    sums |= sums << run;
                    run = 0;
                }
            }
            if ((sums & ~spans).any()) return false;
        }
        return true;
    }

    void search(Mask inventory, Mask used, int freeArea, int initialCorner) {
        if (!freeArea) {
            if (solutions.insert(used).second) {
                std::cout << "witness " << width << " " << used;
                for (auto b : path)
                    std::cout << " " << b.k << "," << b.x << "," << b.y
                              << "," << b.w << "," << b.h;
                std::cout << std::endl;
            }
            return;
        }
        if (++nodes > budget) { cutoff = true; return; }
        std::bitset<54> spans;
        if (!necessary(inventory, freeArea, spans)) return;
        std::vector<Box> best;
        int least = 1000;
        for (int x = 0; x < width;) {
            int right = x + 1, y = floor[x];
            while (right < width && floor[right] == y) ++right;
            if (y < height && (!x || floor[x - 1] > y) && (right == width || floor[right] > y)) {
                std::vector<Box> choices;
                for (Mask m = inventory; m; m &= m - 1) {
                    int k = index(m);
                    for (int o = 0; o < 2; ++o) {
                        int w = k + o, h = k + 1 - o;
                        if (x + w > right || y + h > height) continue;
                        if (!spans[right - x - w] || !spans[height - y - h]) continue;
                        bool other = (x + w == width && y == 0) ||
                                     (x == 0 && y + h == height) ||
                                     (x + w == width && y + h == height);
                        if (initialCorner && other && k > initialCorner) continue;
                        choices.push_back({k, x, y, w, h});
                    }
                }
                if (choices.empty()) return;
                if (int(choices.size()) < least) {
                    least = choices.size();
                    best = std::move(choices);
                }
            }
            x = right;
        }
        std::reverse(best.begin(), best.end());
        for (auto b : best) {
            for (int x = b.x; x < b.x + b.w; ++x) floor[x] += b.h;
            path.push_back(b);
            search(inventory ^ bit(b.k), used | bit(b.k),
                   freeArea - b.w * b.h, initialCorner ? initialCorner : b.k);
            path.pop_back();
            for (int x = b.x; x < b.x + b.w; ++x) floor[x] -= b.h;
            if (cutoff) break;
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 4) return 1;
    int first = std::stoi(argv[1]), last = std::stoi(argv[2]);
    unsigned long long cap = std::stoull(argv[3]);
    for (int k = first; k <= last; ++k) {
        Search solver(k, cap);
        solver.search((Mask(1) << (k - 1)) - 1, 0, k * (k + 1), 0);
        std::cout << "status " << k << " " << solver.solutions.size() << " "
                  << solver.nodes << " " << (solver.cutoff ? "UNKNOWN" : "EXHAUSTED")
                  << std::endl;
    }
}
