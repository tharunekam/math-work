#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>

// Every equality at the depth-14 optimum 1297/13^3 forces a_13 = 1297.
// Preinsert this forced member and enumerate the other sorted positions.
using Word = std::uint64_t;
constexpr int p=1297,q=2197,cap=2000,depth=15,limbs=3*cap/64+3;
struct Layer {
    std::array<Word,limbs> triples{};
    std::array<int,depth*(depth+1)/2> pairs{};
    int size=0, count=0;
    std::array<int,depth> points{};
    bool has(int v) const {return (triples[v/64]>>(v%64))&1;}
    void add(int v) {triples[v/64]|=Word(1)<<(v%64);}
    void insert(int x) {
        for(int i=0;i<count;++i) add(x+pairs[i]);
        for(int i=0;i<size;++i) add(2*x+points[i]);
        add(3*x);
        for(int i=0;i<size;++i) pairs[count++]=x+points[i];
        pairs[count++]=2*x;
        points[size++]=x;
    }
};
std::array<Layer,depth+1> layer;
std::array<std::uint64_t,depth+1> visits{};
std::vector<int> row={0};
void search(int i) {
    ++visits[i-1];
    if(i==depth+1) return;
    if(i==13) {
        row.push_back(p);
        layer[i]=layer[i-1];
        search(i+1);
        row.pop_back();
        return;
    }
    int lo=row.back()+1, hi=p*i*i*i/q;
    if(i<13) hi=std::min(hi,p-13+i);
    if(lo>hi) return;
    const auto &s=layer[i-1];
    std::array<Word,limbs> blocked{};
    int maxt=3*(*std::max_element(s.points.begin(),s.points.begin()+s.size));
    for(int j=0;j<s.count;++j){
        int t=s.pairs[j], b=t%64;
        for(int w=lo/64;w<=std::min(hi/64,(maxt-t)/64);++w) {
            int start=w+t/64;
            Word mask=s.triples[start]>>b;
            if(b) mask|=s.triples[start+1]<<(64-b);
            blocked[w]|=mask;
        }
    }
    for(int w=lo/64;w<=hi/64;++w) {
        Word choices=~blocked[w];
        if(w==lo/64) choices&=~Word(0)<<(lo%64);
        if(w==hi/64&&hi%64!=63) choices&=(Word(1)<<(hi%64+1))-1;
        while(choices) {
            int x=64*w+__builtin_ctzll(choices);
            choices&=choices-1;
            if(s.has(3*x))continue;
            bool good=true;
            for(int j=0;j<s.size;++j) if(s.has(2*x+s.points[j])){good=false;break;}
            if(!good)continue;
            layer[i]=s;
            layer[i].insert(x);
            row.push_back(x);
            if(i>=14) {
                std::cout<<"depth "<<i;
                for(int v:row) std::cout<<' '<<v;
                std::cout<<'\n';
            }
            search(i+1);
            row.pop_back();
        }
    }
}
int main() {
    layer[1].insert(0);
    layer[1].insert(p);
    search(2);
    for(int i=1;i<=depth;++i) std::cout<<visits[i]<<(i<depth?" ":"\n");
}
