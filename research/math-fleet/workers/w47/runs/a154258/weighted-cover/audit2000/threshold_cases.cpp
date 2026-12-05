// Exercise the actual search() with synthetic residue matrices against exhaustive enumeration.
// Renaming the unused C++ main removes its implicit-return special case.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main weighted_program_entry
#include "weighted-core.cpp"
#undef main
#pragma GCC diagnostic pop
#include <cassert>

struct Result { bool cover; uint64_t weighted_leaves; };

Result checked(const vector<int>& mods,const vector<vector<int>>& rows,int repeats=1,int initial_depth=0) {
    // Exhaust every residue assignment, independent of capacities, weights, or pivot order.
    vector<int> pick(mods.size(),0);
    bool oracle=false;
    while(true){
        oracle=true;
        for(const auto& row:rows){
            bool hit=false;for(size_t j=0;j<mods.size();++j)hit|=(row[j]==pick[j]);
            if(!hit){oracle=false;break;}
        }
        if(oracle)break;
        size_t j=0;
        while(j<mods.size() && ++pick[j]==mods[j]){pick[j]=0;++j;}
        if(j==mods.size())break;
    }
    primes=mods;residues.assign(mods.size(),{});
    for(int i=0;i<repeats;++i)for(auto& row:rows)
        for(size_t j=0;j<mods.size();++j)residues[j].push_back(row[j]);
    vector<int> alive(rows.size()*repeats),remaining(mods.size());
    iota(alive.begin(),alive.end(),0);iota(remaining.begin(),remaining.end(),0);
    nodes=capacity_cuts=dual_cuts=max_depth=0;weighted_iters=32;
    bool answer=search(alive,remaining,initial_depth);
    if(answer!=oracle)throw runtime_error("search disagrees with exhaustive assignments");
    return {answer,dual_cuts};
}

int main(){
    // At the root the target is 7; the other prime can cover at most 4.
    // The only cover uses pivot residue 1, with exactly 3 hits. Trying residue 0 fails.
    const vector<vector<int>> equality={{0,0},{0,0},{0,0},{0,0},{1,1},{1,2},{1,3}};
    if(!checked({3,5},equality).cover)return 1;
    auto broken=equality;broken[0][1]=2;
    if(checked({3,5},broken).cover)return 1;
    // Dominant aligned rows conceal three mutually exclusive rare classes. The
    // initial unweighted bound is 10 >= 8, followed by a strict weighted cut.
    vector<vector<int>> overlap={{0,0},{0,0},{0,0},{0,0},{0,0},{1,1},{2,2},{3,3}};
    auto hidden=checked({5,7},overlap,20,2);
    if(hidden.cover || hidden.weighted_leaves==0)return 1;
    int sat=0,unsat=0;
    for(int mask=0;mask<256;++mask){
        vector<vector<int>> rows;
        for(int x=0;x<8;++x)if(mask&(1<<x))
            rows.push_back({x&1,(x>>1)&1,(x>>2)&1});
        const auto ordinary=checked({3,5,7},rows);
        const auto repeated=checked({3,5,7},rows,28,2);
        if(ordinary.cover!=repeated.cover)return 1;
        if(ordinary.cover)++sat;else ++unsat;
    }
    uint32_t rng=703;auto random=[&](){rng=1664525u*rng+1013904223u;return rng;};
    int random_sat=0,random_unsat=0;
    for(int i=0;i<180;++i){
        const vector<int> mods={3,5,7,11};vector<vector<int>> rows;
        int count=5+random()%15;
        vector<int> forced={2,3,4,8};
        for(int k=0;k<count;++k){
            vector<int> row;
            for(auto p:mods)row.push_back((random()>>10)%p);
            if(i%2==0){int j=(random()>>6)%4;row[j]=forced[j];}
            rows.push_back(row);
        }
        auto actual=checked(mods,rows,24,i%2?2:0);
        if(actual.cover)++random_sat;else ++random_unsat;
    }
    cout<<"{\"threshold_equal_true\":true,\"one_entry_mutation_false\":true,"
        <<"\"strict_weighted_cut_count\":"<<hidden.weighted_leaves
        <<",\"boolean_cube_subsets_coverable\":"<<sat<<",\"boolean_cube_subsets_noncoverable\":"<<unsat
        <<",\"random_matrices_coverable\":"<<random_sat<<",\"random_matrices_noncoverable\":"<<random_unsat<<"}\n";
}
