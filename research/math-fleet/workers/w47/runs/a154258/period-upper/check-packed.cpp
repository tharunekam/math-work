#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

struct Column {
    std::vector<uint16_t> label;
    int width;
};

class Checker {
  public:
    std::vector<Column> columns;
    uint64_t nodes = 0, cuts = 0;
    int depth = 0;

    bool feasible(const std::vector<int>& points, const std::vector<int>& active) {
        ++nodes;
        depth = std::max(depth, int(columns.size()-active.size()));
        if (points.empty()) return true;
        if (active.empty()) return false;
        const int n = points.size();
        std::vector<int> weights(n, 256), load(n), histogram, pivotHistogram;
        int pivot = -1;
        int64_t total = int64_t(n)*256, capacity = 0, greatest = 0;
        for (int iter = 0; iter < 18; ++iter) {
            std::fill(load.begin(),load.end(),0);
            capacity = 0;
            greatest = -1;
            for (int c : active) {
                const auto& col = columns[c];
                histogram.assign(col.width,0);
                for (int i=0;i<n;++i) histogram[col.label[points[i]]] += weights[i];
                const auto peak = std::max_element(histogram.begin(),histogram.end());
                const int peakLabel = peak-histogram.begin();
                capacity += *peak;
                if (*peak > greatest) {
                    greatest = *peak;
                    pivot = c;
                    pivotHistogram = histogram;
                }
                for (int i=0;i<n;++i) load[i] += (col.label[points[i]] == peakLabel);
            }
            if (capacity < total) { ++cuts; return false; }
            if (iter == 17 || (iter == 0 && capacity > 2*total)) break;
            total = 0;
            for (int i=0;i<n;++i) {
                int& w=weights[i];
                if (load[i]==0) w=std::min(4096,w+std::max(1,w/4));
                else if (load[i]>1) w=std::max(4,(4*w)/(3+load[i]));
                total+=w;
            }
        }
        // Covers with an unused class are dominated by one selecting a nonempty
        // class at that column. Otherwise even all remaining maxima must suffice.
        const auto minimum = std::max<int64_t>(1,total-(capacity-greatest));
        std::vector<int> rest;
        for (int c : active) if (c!=pivot) rest.push_back(c);
        std::vector<int> child;
        child.reserve(n);
        for (int label=0;label<int(pivotHistogram.size());++label) {
            if (pivotHistogram[label]<minimum) continue;
            child.clear();
            for (int p : points) if (columns[pivot].label[p]!=label) child.push_back(p);
            if (feasible(child,rest)) return true;
        }
        return false;
    }
};

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    std::ifstream in(argv[1],std::ios::binary);
    in.exceptions(std::ios::badbit|std::ios::failbit);
    auto read32 = [&in] { uint32_t n; in.read(reinterpret_cast<char*>(&n),4); return n; };
    uint32_t n=read32(), k=read32();
    if (!n || n>=65536 || !k || k>1000) throw std::runtime_error("invalid header");
    Checker checker;
    for (uint32_t c=0;c<k;++c) {
        uint32_t width = read32();
        if (!width || width>n) throw std::runtime_error("invalid width");
        Column column{std::vector<uint16_t>(n),static_cast<int>(width)};
        in.read(reinterpret_cast<char*>(column.label.data()),n*2);
        if (*std::max_element(column.label.begin(),column.label.end())>=width)
            throw std::runtime_error("invalid label");
        checker.columns.push_back(std::move(column));
    }
    if (in.rdbuf()->sgetc()!=std::char_traits<char>::eof()) throw std::runtime_error("trailing bytes");
    std::vector<int> points(n),active(k);
    std::iota(points.begin(),points.end(),0);
    std::iota(active.begin(),active.end(),0);
    bool covered=checker.feasible(points,active);
    std::cout << "{\"samples\":" << n << ",\"core\":" << k << ",\"feasible\":"
              << (covered?"true":"false") << ",\"nodes\":" << checker.nodes << ",\"cuts\":"
              << checker.cuts << ",\"max_depth\":" << checker.depth << "}\n";
}
