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
    int u, gLow, gHigh;
};
int H;
vector<Row> patterns;
vector<Option> choices[64][6][7];

int sizeOf(int mask) { return popcount(static_cast<unsigned>(mask)); }
int first(int mask) { return countr_zero(static_cast<unsigned>(mask)); }

void makePatterns(Row &row, int i, int low, int sum, int squares) {
    if (squares > 18-2*H || sum + (16-i)*low > -4) return;
    if (i == 16) {
        if (sum == -4 && squares == 18-2*H) patterns.push_back(row);
        return;
    }
    for (int u = low; u <= 4; ++u) {
        row[i] = u;
        makePatterns(row, i+1, u, sum+u, squares+u*u);
    }
}

void prepareDegrees() {
    Row row;
    makePatterns(row, 0, -3, 0, 0);
    cerr<<"histograms "<<patterns.size()<<"\n";

    for (int p = 0; p < int(patterns.size()); ++p) {
        for (int j = 0; j < 16; ++j) {
            int u = patterns[p][j];
            if (j && u == patterns[p][j-1]) continue;
            vector<int> others(patterns[p].begin(), patterns[p].end());
            others.erase(others.begin()+j);
            for (int b = 2; b <= 5; ++b) {
                int incoming = 9-b-u;
                if (incoming < 0 || incoming > 15) continue;
                int minWeight = 0, maxWeight = 0;
                for (int k = 0; k < incoming; ++k) {
                    minWeight += others[k];
                    maxWeight += others[14-k];
                }
                for (int h = 0; h <= 5; ++h) {
                    int base = 5*b-17-h-u*(u+1)/2;
                    int gLow = max({0, base-maxWeight, 5*b-24+H-h});
                    int gHigh = min(7, base-minWeight);
                    if (gLow > gHigh) continue;
                    choices[p][h][b].push_back({u,gLow,gHigh});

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
            int base = 5*blank-17-h-u*(u+1)/2;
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
int signature[6][6][6][8]{};
bool universalTriangle(Triple incidences, int exempt) {
    sort(incidences.begin(),incidences.end());
    int &result = signature[incidences[0]][incidences[1]][incidences[2]][exempt];
    if (result != 0) return result > 0;
    for (int a=2; a<=5; ++a) for (int b=2; b<=5; ++b) for (int c=2; c<=5; ++c) {
        Triple types{8*incidences[0]+a,8*incidences[1]+b,8*incidences[2]+c};
        for (int p=0; p<int(patterns.size()); ++p) {
            if (hasTriangle(p,exempt,types)) { result=1; return true; }
        }
    }
    result=-1;
    return false;
}

array<long,4> counts{};
struct Family {
    Row masks;
    vector<int> holes=vector<int>(H);
    bool shapePasses() {
        if (sizeOf(masks[0])>H-3) return false;
        for (int i=0; i<16; ++i) for (int j=0; j<i; ++j)
            for(int k=0;k<j;k++) if ((masks[i]|masks[j]|masks[k])==(1<<H)-1) return false;
        ++counts[1];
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
        ++counts[2];
        auto missed=[&](int set) {
            return count_if(obstructions.begin(),obstructions.end(),[&](int t){return !(set&t);});
        };
        for (int i=0; i<16; ++i) {
            if (missed(1<<i)<9) return false;
        }
        ++counts[3];return true;
    }
    void run() {
        ++counts[0];
        sort(masks.begin(),masks.end(),[](int a,int b){
            return sizeOf(a)!=sizeOf(b) ? sizeOf(a)>sizeOf(b) : a<b;
        });
        for(int i=0;i<16;++i) for(int j=0;j<H;++j) if(masks[i]&(1<<j)) holes[j]|=1<<i;
        shapePasses();
    }
};

int main(int argc,char**argv) {
    if(argc!=2) return 2;
    H=stoi(argv[1]);if(H<4||H>7)return 2;
    prepareDegrees();
    while(true) {
        Family x;
        if(!(cin>>x.masks[0]))break;
        for(int i=1;i<16;++i)if(!(cin>>x.masks[i]))return 2;
        x.run();
    }
    const array<array<long,4>,4> expected{{{66,1,0,0},{445,8,0,0},{4277,149,0,0},{53286,4148,10,0}}};
    cout<<H;for(auto n:counts)cout<<" "<<n;cout<<"\n";
    return counts!=expected[H-4];
}
