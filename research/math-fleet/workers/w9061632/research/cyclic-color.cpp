#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <vector>
using namespace std;
using Plane = array<int,13>;
struct Model {
    vector<int> masks;
    vector<vector<int>> vertices;
    Plane neighbors{};
    Plane labels{};
    vector<int> choices, colors;
    Plane occupied{};
    bool assign(int remaining) {
        if (!remaining) return true;
        int best=-1, usable=0, min_count=14;
        for (int r=remaining;r;r&=r-1) {
            int j=countr_zero((unsigned)r), c=choices[j], free=0;
            for (int s=c;s;s&=s-1) {
                int col=countr_zero((unsigned)s);
                if (!(masks[j] & occupied[col])) free |= 1<<col;
            }
            int n=popcount((unsigned)free);
            if (!n) return false;
            if (n<min_count) {min_count=n;best=j;usable=free;}
        }
        for (int s=usable;s;s&=s-1) {
            int col=countr_zero((unsigned)s);
            colors[best]=col;
            occupied[col] ^= masks[best];
            if (assign(remaining^(1<<best))) return true;
            occupied[col] ^= masks[best];
        }
        return false;
    }
    bool check() {
        Plane free{};
        for (int v=0;v<13;v++) {
            free[v]=1<<((2*labels[v])%13);
            for (int s=neighbors[v];s;s&=s-1) {
                int w=countr_zero((unsigned)s);
                free[v] |= 1<<((labels[v]+labels[w])%13);
            }
        }
        for (size_t j=0;j<masks.size();j++) {
            int candidates=(1<<13)-1;
            for (int v:vertices[j]) candidates &= free[v];
            if (!candidates) return false;
            choices[j]=candidates;
        }
        occupied.fill(0);
        return assign((1<<masks.size())-1);
    }
    void read(string line) {
        replace(line.begin(),line.end(),',',' ');
        istringstream input(line);
        for (int mask;input>>mask;) {
            masks.push_back(mask);
            vector<int> verts;
            for(int v=0;v<13;v++) if(mask>>v&1) {verts.push_back(v); neighbors[v]|=mask^(1<<v);}
            vertices.push_back(verts);
        }
        choices.resize(masks.size());colors.resize(masks.size());
        iota(labels.begin(),labels.end(),0);
    }
};
int main(int argc,char**argv) {
    int limit=argc>1?stoi(argv[1]):100000;
    
    string line; int index=0;
    while (getline(cin,line)) {
        mt19937 rng(20261208);
        Model m;m.read(line); if(m.masks.empty())return 2;
        int it=0;bool found=false;
        while(it<limit) {
            it++;
            if(m.check()){found=true;break;}
            // Translation fixes the hole and scaling normalizes the first occupied point.
            shuffle(m.labels.begin()+1,m.labels.begin()+12,rng);
        }
        cout << index++ << ' ' << it;
        if(found) {
            for(int label:m.labels) cout << ' ' << label;
            for(int c:m.colors) cout << ' ' << c;
        }
        cout << '\n';
    }
}
