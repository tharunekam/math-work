// Exact labeled replay of the nine-vertex, order-five extension classification.
// Each binary search branch decides one complete tetrahedron orbit. A forced
// dependence rules out all descendants. No quotient by relabeling is used.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Bits = unsigned __int128;
using U64 = std::uint64_t;

int count_bits(Bits x) {
    return std::popcount(U64(x)) + std::popcount(U64(x >> 64));
}
int first_bit(Bits x) {
    const U64 lo = U64(x);
    return lo ? std::countr_zero(lo) : 64 + std::countr_zero(U64(x >> 64));
}
Bits bit(int i) { return Bits(1) << i; }

struct Orbit {
    std::vector<int> tets;
    Bits support = 0;
    Bits tets_mask = 0;
};
struct Census {
    U64 rank_obstruction = 0, triangle_count = 0, middle = 0;
    U64 unit = 0, prime_five = 0, pending = 0;
};

std::vector<int> edges, tris, tets;
std::array<int,512> edge_id{}, tri_id{}, tet_id{};
std::array<Bits,126> tet_boundary{};
std::array<Bits,84> triangle_boundary{}, top_pivots{};
std::array<Bits,84> incident_tets{};
std::array<std::vector<int>,9> chart;
std::vector<Orbit> orbits;
Census tally;

int rotate_vertices(int face) {
    return (face & ~31) | (((face & 31) << 1) & 31) | ((face >> 4) & 1);
}

void initialize() {
    for (int f=0;f<512;f++) {
        const int d=std::popcount(unsigned(f));
        if (d==2) { edge_id[f]=edges.size(); edges.push_back(f); }
        if (d==3) { tri_id[f]=tris.size(); tris.push_back(f); }
        if (d==4) { tet_id[f]=tets.size(); tets.push_back(f); }
    }
    for (int i=0;i<int(tris.size());i++) {
        int f=tris[i];
        for (int v=0;v<9;v++) {
            if (f & (1<<v)) triangle_boundary[i] |= bit(edge_id[f^(1<<v)]);
            else chart[v].push_back(i);
        }
    }
    for (int i=0;i<int(tets.size());i++) {
        int f=tets[i];
        for(int v=0;v<9;v++) if(f & (1<<v)) {
            int row=tri_id[f^(1<<v)];
            tet_boundary[i] |= bit(row);
            incident_tets[row] |= bit(i);
        }
    }
    std::array<bool,126> seen{};
    for (int i=0;i<int(tets.size());i++) if(!seen[i]) {
        Orbit orb;
        int face=tets[i];
        do {
            int j=tet_id[face];
            seen[j]=true; orb.tets.push_back(j);
            orb.tets_mask |= bit(j); orb.support |= tet_boundary[j];
            face=rotate_vertices(face);
        } while(face!=tets[i]);
        orbits.push_back(orb);
    }
    assert(orbits.size()==26 && tets.size()==126 && tris.size()==84);
}

template<std::size_t N> int add_binary(Bits x, std::array<Bits,N>& pivots) {
    while(x) {
        int k=first_bit(x);
        if (!pivots[k]) { pivots[k]=x; return k; }
        x ^= pivots[k];
    }
    return -1;
}

bool has_cone_minor(Bits active, int apex) {
    while(active) {
        const Bits before=active;
        for(int row:chart[apex]) {
            const Bits s=incident_tets[row] & active;
            if(s && !(s & (s-1))) active ^= s;
        }
        if(active==before) return false;
    }
    return true;
}

bool dependent_five(Bits forced) {
    using Column = std::array<int,84>;
    std::array<Column,84> basis{};
    while(forced) {
        int id=first_bit(forced);
        forced &= forced-1;
        Column c{};
        int sign=1, f=tets[id];
        for(int v=0;v<9;v++) if (f & (1<<v)) {
            c[tri_id[f^(1<<v)]]=sign;
            sign=5-sign;
        }
        bool inserted=false;
        for(int j=0;j<84;j++) if(c[j]) {
            if(!basis[j][j]) {
                int inverse=1;
                while(c[j]*inverse%5!=1) ++inverse;
                for(int k=j;k<84;k++) basis[j][k]=c[k]*inverse%5;
                inserted=true;break;
            }
            int scale=c[j];
            for(int k=j;k<84;k++) c[k]=(c[k]+5*5-scale*basis[j][k])%5;
        }
        if(!inserted) return true;
    }
    return false;
}

void check_leaf(Bits forced, Bits support, int columns) {
    const int triangles=count_bits(support);
    if(triangles>28+columns) {++tally.triangle_count;return;}
    std::array<Bits,36> pivots{};
    int rank=0;
    for(Bits s=support;s;s &= s-1)
        rank += add_binary(triangle_boundary[first_bit(s)],pivots)>=0;
    if(triangles-rank>columns) {++tally.middle;return;}
    for (int a=8;a>=0;a--) if(has_cone_minor(forced,a)) {++tally.unit;return;}
    if(dependent_five(forced)) ++tally.prime_five;
    else ++tally.pending;
}

void visit(int i, Bits forced, Bits support, int count) {
    if(i==int(orbits.size())) {check_leaf(forced,support,count);return;}
    visit(i+1,forced,support,count);
    const Orbit& o=orbits[i];
    std::array<int,5> added{};
    int used=0;
    for(int t:o.tets) {
        int j=add_binary(tet_boundary[t],top_pivots);
        if(j<0) {
            tally.rank_obstruction += U64(1) << (orbits.size()-i-1);
            break;
        }
        added[used++]=j;
    }
    if (used==int(o.tets.size()))
        visit(i+1,forced|o.tets_mask,support|o.support,count+used);
    while(used) top_pivots[added[--used]]=0;
}

int main() {
    initialize();
    visit(0,0,0,0);
    U64 all=tally.rank_obstruction+tally.triangle_count+tally.middle+tally.unit+
            tally.prime_five+tally.pending;
    std::cout<<"labeled families "<<all<<"\nrank obstruction "<<tally.rank_obstruction
             <<"\ntriangle count "<<tally.triangle_count<<"\nmiddle homology "<<tally.middle
             <<"\nunit completions "<<tally.unit<<"\nrank loss modulo five "<<tally.prime_five
             <<"\nunresolved "<<tally.pending<<"\n";
    return !(all==(U64(1)<<26) && tally.unit==612690 && tally.prime_five==192 && !tally.pending);
}
