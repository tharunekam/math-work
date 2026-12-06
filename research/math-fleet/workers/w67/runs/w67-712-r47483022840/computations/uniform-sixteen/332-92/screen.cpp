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
int H;
vector<Row> patterns;
vector<Option> choices[128][7][7];

int sizeOf(int mask) { return popcount(static_cast<unsigned>(mask)); }

void makePatterns(Row &row, int i, int low, int sum, int squares) {
    if (squares > 20-2*H || sum + (16-i)*low > -4) return;
    if (i == 16) {
        if (sum == -4 && squares == 20-2*H) patterns.push_back(row);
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
    cerr<<"histograms "<<patterns.size()<<"\n";
    for (int p = 0; p < int(patterns.size()); ++p) {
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
                for (int h = 0; h <= H-2; ++h) {
                    int base = 5*b-16-h-u*(u+1)/2;
                    int qLow = max({0, base-maxWeight, 5*b-24+H-h});
                    int qHigh = min(7-u, base-minWeight);
                    if (qLow > qHigh) continue;
                    choices[p][h][b].push_back({u,qLow,qHigh});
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
            int base = 5*blank-16-h-u*(u+1)/2;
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


// A signature records the three hole incidences and a relaxed count of exempt outsiders.
int signature[7][7][7][9]{};
bool universalTriangle(Triple incidences, int exempt) {
    sort(incidences.begin(),incidences.end());
    int &result = signature[incidences[0]][incidences[1]][incidences[2]][exempt];
    if (result != 0) return result > 0;
    for (int a=2; a<=6; ++a) for (int b=2; b<=6; ++b) for (int c=2; c<=6; ++c) {
        Triple types{8*incidences[0]+a,8*incidences[1]+b,8*incidences[2]+c};
        for (int p=0; p<int(patterns.size()); ++p) {
            if (hasTriangle(p,exempt,types)) { result=1; return true; }
        }
    }
    result=-1;
    return false;
}

struct Statistics {
    int shapes=0, incidence=0, amount=0, singles=0, pairs=0;
} stats;

struct Search {
    Row masks{}, lower{};
    array<Row,16> pairLower{};
    vector<int> holes=vector<int>(H);


    bool shapePasses() {
        if (sizeOf(masks[0])>H-2) return false;
        for (int i=0; i<16; ++i) for (int j=0; j<i; ++j)
            if ((masks[i]|masks[j])==(1<<H)-1) return false;
        ++stats.incidence;
        vector<int> obstructions;
        for (int i=0; i<16; ++i) for (int j=0; j<i; ++j) for (int k=0; k<j; ++k) {
            int t=(1<<i)|(1<<j)|(1<<k);
            bool hole=find(holes.begin(),holes.end(),t)!=holes.end();
            int outsiders=0;
            if (!hole) for (int h:holes) if (sizeOf(h&t)==2) outsiders |= h & ~t;
            if (hole || universalTriangle({sizeOf(masks[i]),sizeOf(masks[j]),sizeOf(masks[k])},sizeOf(outsiders)))
                obstructions.push_back(t);
        }
        if (obstructions.size()<13) return false;
        ++stats.amount;
        auto missed=[&](int set) {
            return count_if(obstructions.begin(),obstructions.end(),[&](int t){return !(set&t);});
        };
        for (int i=0; i<16; ++i) {
            lower[i]=14-missed(1<<i);
            if (lower[i]>6) return false;
        }
        ++stats.singles;
        for (int i=0; i<16; ++i) for (int j=0; j<i; ++j) {
            pairLower[i][j]=15-missed((1<<i)|(1<<j));
            if (pairLower[i][j]>12) return false;
        }
        ++stats.pairs;
        return true;
    }

    void run() {
        ++stats.shapes;
        sort(masks.begin(),masks.end(),[](int a,int b){
            return sizeOf(a)!=sizeOf(b) ? sizeOf(a)>sizeOf(b) : a<b;
        });
        for (int i=0; i<16; ++i) for (int j=0; j<H; ++j)
            if (masks[i] & (1<<j)) holes[j] |= 1<<i;
        if (!shapePasses()) return;
        for (int i=0;i<16;++i) cout << masks[i] << (i==15?'\n':' ');

    }
};

int main(int argc,char** argv) {
    if (argc != 2) return 2;
    H=stoi(argv[1]);
    if (H < 4 || H > 8) return 2;
    prepareDegrees();
    while (true) {
        Search x;
        if (!(cin>>x.masks[0])) break;
        for (int i=1; i<16; ++i) if (!(cin>>x.masks[i])) return 2;
        x.run();
    }
    for (int a=0; a<=H-2; ++a) for (int b=a; b<=H-2; ++b)
        for (int c=b; c<=H-2; ++c) for (int m=0; m<=H; ++m)
            if (signature[a][b][c][m] == -1)
                cout<<"excluded "<<a<<' '<<b<<' '<<c<<' '<<m<<'\n';
    cerr<<"Shapes "<<stats.shapes<<", incidence "<<stats.incidence<<", count "<<stats.amount
        <<", singleton "<<stats.singles<<", pair "<<stats.pairs<<'\n';
    return 0;
}
