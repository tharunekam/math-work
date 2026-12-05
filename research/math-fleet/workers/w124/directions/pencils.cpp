#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using Bits = unsigned __int128;
using Vec = std::vector<int>;
constexpr Bits one(int i) { return Bits(1) << i; }
int count(Bits b) { return std::popcount(uint64_t(b)) + std::popcount(uint64_t(b >> 64)); }
int first(Bits b) { return uint64_t(b) ? std::countr_zero(uint64_t(b)) : 64 + std::countr_zero(uint64_t(b >> 64)); }
constexpr Bits all_points = (one(66)-1);
std::array<Bits,143> blocks;
std::array<int,10> erased;
int size_s, design, min_fix, max_fix;
uint64_t orbit_sets=0, weighted=0, extra_sets=0, pencil_nodes=0, replacements=0, extra_pencils=0;
std::ofstream certificates;

// For one erasure, each variable denotes whether the reconstructed point lies in
// one particular affected block. Its restrictions outside S must partition the complement.
struct Fiber {
    Bits S, outside, eligible=0, empty=0;
    int n=0;
    std::array<Bits,66> rows{};
    std::array<Bits,128> footprints{}, conflicts{};
    std::array<int,128> capacity{}, original_index{};
    std::vector<Bits> all, old, chosen;

    explicit Fiber(Bits removed):S(removed),outside(all_points ^ S) {
        for (int j=0;j<143;++j) if (blocks[j]&S) {
            int i=n++; assert(i<127);
            original_index[i]=j;
            capacity[i]=count(blocks[j]&S);
            footprints[i]=blocks[j]&outside;
            if (!footprints[i]) empty|=one(i);
            for(Bits a=footprints[i];a;a&=a-1) rows[first(a)] |= one(i);
        }
        eligible=one(n)-1;
        for (int i=0;i<n;++i) {
            conflicts[i]=one(i);
            for(Bits a=footprints[i];a;a&=a-1) conflicts[i] |= rows[first(a)];
        }
        for(Bits a=S;a;a&=a-1) {
            Bits pencil=0;
            for(int i=0;i<n;++i) if(blocks[original_index[i]]&one(first(a))) pencil|=one(i);
            assert(count(pencil)==13);
            old.push_back(pencil);
        }
    }
    void cover(Bits left, Bits avail, Bits selected, int depth) {
        ++pencil_nodes;
        if (!left) {
            Bits choices=empty&avail, add=choices;
            for (;;) {
                if(depth+count(add)==13) all.push_back(selected|add);
                if(!add) break;
                add=(add-1)&choices;
            }
            return;
        }
        if(depth>=13) return;
        Bits best=0;int limit=100;
        for(Bits a=left;a;a&=a-1) {
            Bits cand=rows[first(a)]&avail;
            int length=count(cand);
            if (!length) return;
            if (length<limit) {limit=length;best=cand;}
        }
        for(;best;best&=best-1) {
            int i=first(best);
            cover(left^footprints[i],avail&~conflicts[i],selected|one(i),depth+1);
        }
    }
    void glue(size_t start,bool novel) {
        if(chosen.size()==size_t(size_s)) {
            if(!novel) return;
            for(int i=0;i<n;++i) if(capacity[i]) return;
            ++replacements;
            certificates<<"{\"design\":"<<design<<",\"s\":"<<size_s<<",\"erased\":[";
            for(int j=0;j<size_s;++j) certificates<<(j?",":"")<<erased[j]+1;
            certificates<<"],\"pencils\":[";
            for(size_t j=0;j<chosen.size();++j) {
                certificates<<(j?",[":"[");bool comma=false;
                for(Bits b=chosen[j];b;b&=b-1) {certificates<<(comma?",":"")<<original_index[first(b)];comma=true;}
                certificates<<"]";
            }
            certificates<<"]}\n"; certificates.flush();
            return;
        }
        for(size_t j=start;j<all.size();++j) {
            Bits p=all[j];bool ok=true;
            for(Bits q:chosen) if(count(p&q)!=1){ok=false; break;}
            if(!ok) continue;
            for(Bits a=p;a;a&=a-1) if(!capacity[first(a)]){ok=false;break;}
            if(!ok) continue;
            for(Bits a=p;a;a&=a-1) --capacity[first(a)];
            chosen.push_back(p);
            glue(j+1,novel || std::find(old.begin(),old.end(),p)==old.end());
            chosen.pop_back();
            for(Bits a=p;a;a&=a-1) ++capacity[first(a)];
        }
    }
    void solve() {
        cover(outside,eligible,0,0);
        std::sort(all.begin(),all.end());
        assert(std::adjacent_find(all.begin(),all.end())==all.end());
        for(Bits p:old) assert(std::binary_search(all.begin(),all.end(),p));
        extra_pencils+=all.size()-old.size();
        if(all.size()>old.size()) {++extra_sets;glue(0,false);}
    }
};
Bits rotate(Bits s) {
    Bits t=s&1;
    constexpr unsigned mask=(1u<<13)-1;
    for(int i=1;i<66;i+=13) {
        unsigned v=unsigned(s>>i)&mask;
        t|=(Bits(((v<<1)&mask)|(v>>12))<<i);
    }
    return t;
}
void sets(int begin,int depth,Bits s) {
    if(depth==size_s) {
        if(erased[0]<min_fix || erased[0]>max_fix) return;
        Bits y=rotate(s);int period=1;
        while(y!=s){if(y<s)return;y=rotate(y);++period;}
        ++orbit_sets;weighted+=period;
        Fiber fiber(s);fiber.solve();return;
    }
    for(int i=begin;i<=66-size_s+depth;++i) {
        erased[depth]=i;
        sets(i+1,depth+1,s|one(i));
    }
}
int main(int argc,char**argv) {
    if(argc!=7)return 2;
    design=std::stoi(argv[1]);size_s=std::stoi(argv[2]);min_fix=std::stoi(argv[3]);max_fix=std::stoi(argv[4]);
    if(design<1||design>3||size_s<1||size_s>9||min_fix<0||max_fix>65||min_fix>max_fix)return 2;
    std::ifstream data(argv[5]);int p=0;
    for(int d=1;d<=design;++d) for(Bits &b:blocks) {
        b=0;for(int k=0;k<6;++k){if(!(data>>p)||p<1||p>66)return 3;b|=one(p-1);}
        assert(count(b)==6);
    }
    for(auto b:blocks)assert(std::find(blocks.begin(),blocks.end(),rotate(b))!=blocks.end());
    for(int i=0;i<66;++i)for(int j=0;j<i;++j) {
        int hits=0;for(auto b:blocks)hits+=bool(b&one(i)) && bool(b&one(j));
        assert(hits==1);
    }
    certificates.open(argv[6]); if(!certificates)return 4;
    sets(0,0,0);
    std::cout<<"{\"design\":"<<design<<",\"erased_count\":"<<size_s<<",\"orbits\":"<<orbit_sets
             <<",\"labelled_sets\":"<<weighted<<",\"cover_nodes\":"<<pencil_nodes
             <<",\"extra_pencils\":"<<extra_pencils<<",\"orbits_with_extra\":"<<extra_sets
             <<",\"nontrivial_completions\":"<<replacements<<"}\n";
}
