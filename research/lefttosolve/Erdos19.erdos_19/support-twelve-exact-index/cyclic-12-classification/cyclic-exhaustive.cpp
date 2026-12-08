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
            int candidates=(1<<13)-2;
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

bool matching(const Plane& adj, int live, std::mt19937& rng, std::vector<std::pair<int,int>>& edges) {
    if(!live) return true;
    int point=-1,count=14;
    for(int bits=live;bits;bits &= bits-1){
        int x=std::countr_zero((unsigned)bits),n=std::popcount((unsigned)(live&adj[x]));
        if(n<count) {point=x;count=n;}
    }
    std::vector<int> choices;
    for(int bits=live&adj[point];bits;bits &= bits-1) choices.push_back(std::countr_zero((unsigned)bits));
    std::shuffle(choices.begin(),choices.end(),rng);
    for(int y:choices) {
        edges.emplace_back(point,y);
        if(matching(adj,live^(1<<point)^(1<<y),rng,edges)) return true;
        edges.pop_back();
    }
    return false;
}

struct Exhaustive {
    Model m; unsigned long long trials=0,perfect=0;
    std::vector<std::pair<int,int>> pairs;
    bool labeled(int idx, int left) {
        if(idx==6){ ++trials;return m.check(); }
        auto [a,b]=pairs[idx];
        for(int k=1;k<=6;k++)if(left&(1<<k)){
            m.labels[a]=k; m.labels[b]=13-k;
            if(labeled(idx+1,left^(1<<k)))return true;
            m.labels[a]=13-k; m.labels[b]=k;
            if(labeled(idx+1,left^(1<<k)))return true;
        }
        return false;
    }
    bool matching(int live) {
        if(!live) {
            ++perfect;
            auto [a,b]=pairs.front();
            m.labels[12]=0;m.labels[a]=1;m.labels[b]=12;
            return labeled(1,124);
        }
        int a=std::countr_zero((unsigned)live);
        for(int rem=m.neighbors[a]&live;rem;rem&=rem-1){
            int b=std::countr_zero((unsigned)rem);
            pairs.emplace_back(a,b);
            if(matching(live^(1<<a)^(1<<b)))return true;
            pairs.pop_back();
        }
        return false;
    }
};
int main() {
    std::string line;
    while(std::getline(std::cin,line)){
        Exhaustive s;s.m.read(line);
        bool ok=s.matching(4095);
        std::cout<<ok<<' '<<s.perfect<<' '<<s.trials;
        if(ok){for(int c:s.m.labels)std::cout<<' '<<c;for(int c:s.m.colors)std::cout<<' '<<c;}
        std::cout<<std::endl;
    }
}
