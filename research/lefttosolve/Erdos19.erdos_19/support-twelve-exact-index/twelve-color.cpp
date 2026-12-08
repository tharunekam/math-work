#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

class TwelveColor {
    using Word = uint64_t;
    array<Word,64> adjacent{};
    array<Word,12> occupied{};
    array<unsigned,64> priority{};
    mt19937 rng;
    Word remaining = 0;
    unsigned budget = 0;
    vector<int> vertexOrder;
    bool search(Word live) {
        if (!live) return true;
        if (!budget) return false;
        --budget;
        int best = -1, possible = 0, bestScore = -1;
        for (Word r=live; r; r&=r-1) {
            int j = countr_zero(r), mask = 0;
            for (int c=0;c<12;c++) if (!(adjacent[j] & occupied[c])) mask |= 1<<c;
            if (!mask) return false;
            int score = (12-popcount((unsigned)mask))*32768
                        + popcount(adjacent[j]&live)*256 + priority[j];
            if (score>bestScore) {bestScore=score;best=j;possible=mask;}
        }
        Word bit=Word(1)<<best;
        for (int c:vertexOrder) {
            if (!(possible>>c&1)) continue;
            occupied[c] |= bit;
            colors[best]=c;
            if (search(live^bit)) return true;
            occupied[c] ^= bit;
        }
        return false;
    }
public:
    vector<int> lines,colors;
    TwelveColor(const vector<int>& blocks,unsigned seed) : rng(seed),vertexOrder(12),lines(blocks) {
        for(int i=1;i<13;i++) for(int j=0;j<i;j++){
            int mask=(1<<i)|(1<<j);
            if(none_of(blocks.begin(),blocks.end(),[&](int b){return (b&mask)==mask;}))
                lines.push_back(mask);
        }
        sort(lines.begin(),lines.end());
        if(lines.size()>64) throw runtime_error("too many lines");
        colors.resize(lines.size(),-1);
        iota(vertexOrder.begin(),vertexOrder.end(),0);
        for(size_t i=0;i<lines.size();i++){
            for(size_t j=0;j<lines.size();j++)
                if(i!=j && (lines[i]&lines[j])) adjacent[i] |= Word(1)<<j;
            if(lines[i]>>12&1) {
                if(popcount((unsigned)lines[i])!=2) throw runtime_error("hole belongs to a large line");
                int mate=countr_zero((unsigned)(lines[i]^(1<<12)));
                colors[i]=mate; occupied[mate] |= Word(1)<<i;
            } else remaining |= Word(1)<<i;
        }
    }
    int solve(int retries,unsigned nodes) {
        for(int attempt=1;attempt<=retries;attempt++){
            for(auto& p:priority) p=rng()%256;
            shuffle(vertexOrder.begin(),vertexOrder.end(),rng);
            budget=nodes;
            if(search(remaining)) return attempt;
        }
        return 0;
    }
};
int main(int argc,char**argv) {
    int retries=argc>1?stoi(argv[1]):20;
    unsigned nodes=argc>2?stoul(argv[2]):250;
    string line;unsigned idx=0;
    while(getline(cin,line)){
        replace(line.begin(),line.end(),',',' ');istringstream in(line);
        vector<int> row;for(int mask;in>>mask;)row.push_back(mask);
        TwelveColor model(row,20261208+idx);
        int attempt=model.solve(retries,nodes);
        cout<<idx++<<' '<<attempt;
        if(attempt) for(int c:model.colors)cout<<' '<<c;
        cout<<'\n';
    }
}
