#include <algorithm>
#include <array>
#include <bit>
#include <compare>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>

using namespace std;
using Row = array<int, 16>;
using Triple = array<int, 3>;

struct Option {
    int u, qLow, qHigh;
};
vector<Row> patterns;
vector<Option> choices[9][5][7];
int qFloor[5][7];
int sizeOf(int mask) { return popcount(static_cast<unsigned>(mask)); }
int first(int mask) { return countr_zero(static_cast<unsigned>(mask)); }

void makePatterns(Row &row, int i, int low, int sum, int squares) {
    if (squares > 15 || sum + (16-i)*low > -5) return;
    if (i == 16) {
        if (sum == -5 && squares == 15) patterns.push_back(row);
        return;
    }
    for (int u = low; u <= 4; ++u) {
        row[i] = u;
        makePatterns(row, i+1, u, sum+u, squares+u*u);
    }
}

void prepareDegrees() {
    Row row;
    makePatterns(row, 0, -4, 0, 0);
    if (patterns.size() != 9) abort();
    for (auto &byDegree : qFloor) fill(begin(byDegree), end(byDegree), 17);
    for (int p = 0; p < 9; ++p) {
        for (int j = 0; j < 16; ++j) {
            int u = patterns[p][j];
            if (j && u == patterns[p][j-1]) continue;
            vector<int> others(patterns[p].begin(), patterns[p].end());
            others.erase(others.begin()+j);
            for (int b = 2; b <= 6; ++b) {
                int incoming = 9-b-u;
                if (incoming < 0 || incoming > 15) continue;
                int minWeight = 0, maxWeight = 0;
                for (int k = 0; k < incoming; ++k) {
                    minWeight += others[k];
                    maxWeight += others[14-k];
                }
                for (int h = 0; h <= 4; ++h) {
                    int base = 4*b-13-h-u*(u+1)/2;
                    int qLow = max({0, (5-b)/2, base-maxWeight});
                    int qHigh = min(7-b-u, base-minWeight);
                    if (qLow > qHigh) continue;
                    choices[p][h][b].push_back({u,qLow,qHigh});
                    qFloor[h][b] = min(qFloor[h][b],qLow);
                }
            }
        }
    }
}

struct TriangleKey {
    int pattern, exemptions;
    Triple types;
    auto operator<=>(const TriangleKey&) const = default;
};
map<TriangleKey, bool> cache;

bool hasTriangle(int p, int exemptions, Triple types) {
    sort(types.begin(), types.end());
    TriangleKey key{p,exemptions,types};
    if (auto it = cache.find(key); it != cache.end()) return it->second;
    array<int,9> histogram{};
    for (int u : patterns[p]) ++histogram[u+4];
    array<vector<Option>,3> possible;
    for (int j=0; j<3; ++j) possible[j] = choices[p][types[j]/8][types[j]%8];
    for (auto a : possible[0]) for (auto b : possible[1]) for (auto c : possible[2]) {
        auto outside = histogram;
        array<Option,3> marked{a,b,c};
        int degree = 27, targetLow = 0, targetHigh = 0;
        bool valid = true;
        for (int j=0; j<3; ++j) {
            auto [u,lo,hi] = marked[j];
            if (--outside[u+4] < 0) { valid = false; break; }
            int h = types[j]/8, blank = types[j]%8;
            degree -= blank+u;
            int base = 4*blank-13-h-u*(u+1)/2;
            targetLow += base-hi;
            targetHigh += base-lo;
        }
        int excess = degree-2*(13-exemptions);
        if (!valid || excess < 0 || degree > 39) continue;
        auto extreme = [&](bool maximize) {
            // To minimize, drop the lower bounds on the greatest deviations.
            auto good = outside;
            int left = exemptions;
            for (int k=0; k<9; ++k) {
                int i = maximize ? k : 8-k;
                int take = min(left,good[i]);
                good[i] -= take;
                left -= take;
            }
            int value = 0;
            for (int i=0; i<9; ++i) value += 2*good[i]*(i-4);
            left = excess;
            for (int k=0; k<9; ++k) {
                int i = maximize ? 8-k : k;
                int capacity = 3*outside[i]-2*good[i];
                int take = min(left,capacity);
                value += take*(i-4);
                left -= take;
            }
            return value;
        };
        if (extreme(false) <= targetHigh && extreme(true) >= targetLow)
            return cache[key] = true;
    }
    return cache[key] = false;
}

struct Search {
    Row masks, blank;
    array<int,6> holes{};
    vector<int> covers;
    int assignments = 0, survivors = 0;

    int cost(int cover, int assigned) const {
        int result = 0;
        for (; cover; cover &= cover-1) {
            int j = first(cover);
            result += j < assigned ? blank[j]-1 : 5;
        }
        return result;
    }

    bool triangleInComplement(int p, int cover) const {
        for (int i=0; i<16; ++i) for (int j=0; j<i; ++j) for (int k=0; k<j; ++k) {
            int mask = (1<<i) | (1<<j) | (1<<k);
            if (mask & cover) continue;
            int exceptional = 0;
            for (int hole : holes)
                if (sizeOf(hole & mask)==2) exceptional |= hole & ~mask;
            Triple types{8*sizeOf(masks[i])+blank[i],8*sizeOf(masks[j])+blank[j],
                         8*sizeOf(masks[k])+blank[k]};
            if (hasTriangle(p,sizeOf(exceptional),types)) return true;
        }
        return false;
    }

    void examine() {
        ++assignments;
        vector<int> tight, compatible;
        for (int c : covers) if (cost(c,16)==13) tight.push_back(c);
        bool survives = false;
        for (int p=0; p<9; ++p) {
            bool local = true;
            for (int i=0; i<16; ++i)
                if (choices[p][sizeOf(masks[i])][blank[i]].empty()) local = false;
            if (!local) continue;
            compatible.push_back(p);
            if (all_of(tight.begin(),tight.end(),[&](int c){return triangleInComplement(p,c);}))
                survives = true;
        }
        if (!survives) return;
        ++survivors;
        for (int m : masks) cout << m << ' ';
        for (int b : blank) cout << b << ' ';
        for (int i=0; i<16; ++i) for (int j=0; j<i; ++j) for (int k=0; k<j; ++k) {
            int mask = (1<<i) | (1<<j) | (1<<k);
            bool obstruction = find(holes.begin(),holes.end(),mask)!=holes.end();
            if (!obstruction) {
                int bad = 0;
                for (int h : holes) if (sizeOf(h & mask)==2) bad |= h & ~mask;
                Triple types{8*sizeOf(masks[i])+blank[i],8*sizeOf(masks[j])+blank[j],
                             8*sizeOf(masks[k])+blank[k]};
                obstruction = any_of(compatible.begin(),compatible.end(),[&](int p){
                    return hasTriangle(p,sizeOf(bad),types);
                });
            }
            if (obstruction) cout << mask << ' ';
        }
        cout << '\n';
    }

    void assign(int i, int sum, int q) {
        if (q>16 || sum+2*(16-i)>58 || sum+6*(16-i)<58) return;
        for (int c : covers) if (cost(c,i)<13) return;
        if (i==16) { examine(); return; }
        int low = i && masks[i]==masks[i-1] ? blank[i-1] : 2;
        for (int b=low; b<=6; ++b) {
            blank[i]=b;
            assign(i+1,sum+b,q+qFloor[sizeOf(masks[i])][b]);
        }
    }

    void run() {
        sort(masks.begin(),masks.end(),[](int a, int b) {
            return sizeOf(a) != sizeOf(b) ? sizeOf(a)>sizeOf(b) : a<b;
        });
        if (sizeOf(masks[0])>4) return;
        for (int j=0; j<16; ++j) for (int k=0; k<6; ++k)
            if (masks[j] & (1<<k)) holes[k] |= 1<<j;
        for (int set=1; set<65536; ++set) {
            if (sizeOf(set)>6) continue;
            if (any_of(holes.begin(),holes.end(),[&](int h){return !(h & set);})) continue;
            if (sizeOf(set)<3) return;
            if (none_of(covers.begin(),covers.end(),[&](int c){return (set & c)==c;}))
                covers.push_back(set);
        }
        assign(0,0,0);
    }
};

int main() {
    prepareDegrees();
    int shapes=0, feasibleShapes=0, assignments=0, survivors=0;
    while (true) {
        Search search{};
        if (!(cin >> search.masks[0])) break;
        for (int i=1; i<16; ++i) if (!(cin >> search.masks[i])) return 2;
        search.run();
        ++shapes;
        feasibleShapes += search.assignments>0;
        assignments += search.assignments;
        survivors += search.survivors;
    }
    cerr << "Shapes: " << shapes << "; with eligible degrees: " << feasibleShapes
         << "; degree assignments: " << assignments << "; survivors: " << survivors << '\n';
    return !(shapes==4277 && feasibleShapes==759 && assignments==261903 && survivors==2049);
}
