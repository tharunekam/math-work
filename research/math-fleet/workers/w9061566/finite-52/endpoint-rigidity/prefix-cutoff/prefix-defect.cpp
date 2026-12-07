// Exact decision search for the lower-end defect of covered ordered-cap-seven sets.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

constexpr int loss[8] = {0,12,8,16,8,12,0,0};
struct Search {
    int stop, budget;
    unsigned long long nodes = 0;
    std::vector<int> points{0}, counts, answer;
    int attainable[8][5]{};

    Search(int n, int b) : stop(n), budget(b), counts(2*n+1, 0) {
        counts[0] = 1;
        for (int old = 0; old <= 7; ++old)
            for (int additions = 0; additions <= 4; ++additions) {
                int lower = 10000;
                for (int r = old; r <= std::min(7, old + 2*additions); r += 2)
                    if (r > 0) lower = std::min(lower, loss[r]);
                attainable[old][additions] = lower;
            }
    }

    // Below 2*n, each new summand pairs with a distinct old summand <= j-n.
    int future_minimum(int n) const {
        int lower = 0, candidates = 0;
        for (int j = n; j <= std::min({stop, 2*n-1, n+12}); ++j) {
            while (candidates < int(points.size()) && points[candidates] <= j-n)
                ++candidates;
            lower += attainable[counts[j]][std::min(4,candidates)];
        }
        return lower;
    }

    bool visit(int n, int spent) {
        ++nodes;
        if (spent > budget) return false;
        if (n > stop) { answer = points; return true; }
        if (spent + future_minimum(n) > budget) return false;
        int old = counts[n];
        bool can_add = counts[2*n] < 7;
        for (int a : points) if (counts[n+a] > 5) can_add = false;
        std::array<int,2> choices{0,1};
        if (can_add && (!old || loss[old+2] < loss[old])) std::swap(choices[0], choices[1]);
        for (int pick : choices) {
            if (!pick) {
                if (old && visit(n+1, spent+loss[old])) return true;
            } else if (can_add) {
                for (int a : points) counts[n+a] += 2;
                ++counts[2*n];
                points.push_back(n);
                if (visit(n+1, spent+loss[old+2])) return true;
                points.pop_back();
                --counts[2*n];
                for (int a : points) counts[n+a] -= 2;
            }
        }
        return false;
    }
};
int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int n=std::stoi(argv[1]), b=std::stoi(argv[2]);
    if (n<0 || n>10000 || b<0) return 2;
    Search search(n,b);
    bool found=search.visit(1,12);
    std::cout<<"{\"end\":"<<n<<",\"budget\":"<<b<<",\"witness\":"<<(found?"true":"false")
             <<",\"nodes\":"<<search.nodes<<",\"points\":[";
    for (size_t i=0;i<search.answer.size();++i) std::cout<<(i?",":"")<<search.answer[i];
    std::cout<<"]}\n";
}
