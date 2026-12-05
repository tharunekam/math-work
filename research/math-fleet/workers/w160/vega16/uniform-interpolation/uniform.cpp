// Exact polarization of the eight ordered half policies on the Vega graph.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
constexpr int vertices = 16;
constexpr int policies = 8;
constexpr int features = (policies + 1) * vertices;
using Vec = std::array<int, vertices>;
using Row = std::array<std::int16_t, features>;
using Wide = std::int64_t;
struct Policy { int mask, weight; Vec first{}, second{}, order{}; };
struct Point { Row value{}, degree{}; int mass{}, cross{}; };
std::vector<std::pair<int, int>> edges;
Vec degree(const Vec& v) {
    Vec answer{};
    for (const auto& [a, b] : edges) {
        answer[a] += v[b];
        answer[b] += v[a];
    }
    return answer;
}
int dot(const Row& a, const Row& b) {
    int result = 0;
    for (int k = 0; k < features; ++k) result += int(a[k]) * int(b[k]);
    return result;
}
void put(Point& row, int bank, const Vec& v, int weight) {
    Vec d = degree(v);
    for (int j = 0; j < vertices; ++j) {
        int k = vertices * bank + j;
        if (std::abs(v[j]) > 180 || std::abs(weight * d[j]) > 32767)
            throw std::runtime_error("coordinate bound");
        row.value[k] = v[j];
        row.degree[k] = weight * d[j];
    }
}
}
int main() {
    int ne, n;
    if (!(std::cin >> ne >> n) || ne != 41 || n != 19688) return 1;
    for (int k=0; k<ne; ++k) {
        int a, b; std::cin >> a >> b;
        if (a<0 || a>=b || b>=vertices) return 2;
        edges.emplace_back(a, b);
    }
    std::array<Policy, policies> ps{};
    int weightSum=0, uniform=0;
    for (Policy& p : ps) {
        std::cin >> p.mask >> p.weight;
        Vec h{}, k{};
        for (int j=0; j<vertices; ++j) { h[j]=(p.mask>>j)&1; k[j]=1-h[j]; }
        if (std::accumulate(h.begin(),h.end(),0)!=8 || p.weight<=0) return 3;
        p.first=degree(h); p.second=degree(k);
        std::iota(p.order.begin(),p.order.end(),0);
        std::stable_sort(p.order.begin(),p.order.end(),[&p](int i,int j) {
            return p.first[i]-p.second[i] < p.first[j]-p.second[j];
        });
        for (const auto& [a,b]:edges) uniform+=p.weight*(h[a]==h[b]);
        weightSum+=p.weight;
    }
    if (weightSum!=200 || 10*uniform!=83*weightSum) return 4;
    std::vector<Point> pts(n);
    for (Point& row : pts) {
        Vec v{};
        for (int& x : v) { std::cin >> x; if (x<0) return 5; }
        row.mass=std::accumulate(v.begin(),v.end(),0);
        if (row.mass<=0 || row.mass>180) return 6;
        for (int a=0; a<policies; ++a) {
            const Policy& p=ps[a];
            Vec signedPart{};
            int remaining=row.mass;
            for (int j:p.order) {
                int take=std::min(remaining,2*v[j]);
                remaining-=take;
                signedPart[j]=take-v[j];
                row.cross+=p.weight*(take*p.first[j]+(2*v[j]-take)*p.second[j]);
            }
            if (remaining) return 7;
            put(row,a,signedPart,p.weight);
        }
        put(row,policies,v,weightSum);
        if (25*row.cross>2*6400*row.mass) return 8;
    }
    if (!std::cin) return 9;
    int radius=500, wi=-1, wj=-1;
    Wide failing=0, count=0;
    for (int i=0; i<n; ++i) for (int j=0; j<=i; ++j) {
        const Point& x=pts[i]; const Point& y=pts[j];
        // Each signed part is coordinatewise dominated in absolute value by its
        // capacity. The absolute dot is bounded by 400 * 180^2, even as a sum
        // of absolute terms, so signed 32-bit accumulation is sufficient.
        const Wide terminal=dot(x.degree,y.value);
        const Wide product=x.mass*y.mass;
        const Wide first=Wide(x.cross)*y.mass+Wide(y.cross)*x.mass;
        auto excess=[&](int k)->Wide {
            const Wide l=1000-k;
            return 415*product*l*l + first*k*l + 16*terminal*k*k
                   - 512*product*1000000;
        };
        while (excess(radius)>0) {
            failing=excess(radius);
            wi=i; wj=j; --radius;
            if (radius<0) return 10;
        }
        ++count;
    }
    if (count!=193818516 || radius>=500 || wi<0) return 11;
    std::cout << radius << ' ' << count << ' ' << wi << ' ' << wj << ' ' << failing << '\n';
}
