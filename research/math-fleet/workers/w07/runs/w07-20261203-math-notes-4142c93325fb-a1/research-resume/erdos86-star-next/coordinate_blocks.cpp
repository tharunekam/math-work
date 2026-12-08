// Exact enumerator for invariance under permutations within named coordinate blocks.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using Bits=std::uint64_t;
Bits one(int i){return Bits(1)<<i;}
int first(Bits bits){return std::countr_zero(bits);}
std::vector<Bits> rows;
std::vector<std::vector<Bits>> incident;
Bits universe;
std::uint64_t nodes=0,maximal=0,positive=0,attaining=0;
Bits example=0;
int n=0, N=0, best=-99999;
std::vector<int> block, vertex_class, representative, multiplicity;
std::vector<std::vector<Bits>> variable;

void inspect(Bits kept){
    ++maximal;
    const int q=representative.size();
    int degree[256]={},stars[256]={};
    int field_sum=0;
    for(int a=0;a<q;++a){
        int v=representative[a];
        for(int i=0;i<n;++i)if(variable[v][i]&kept)stars[a]|=1<<i;
        degree[a]=std::popcount(unsigned(stars[a]));
        int field=2*degree[a]-n;field_sum+=multiplicity[a]*field*field;
    }
    int defect=(field_sum-n*N)/8;
    if(defect>0)++positive;
    if(defect<best)return;
    for(int a=0;a<q;++a){
        int v=representative[a], costs[8]={}, conflicts[8]={},oldcost=0;
        for(int i=0;i<n;++i){
            costs[i]=degree[vertex_class[v^(1<<i)]]-bool((1<<i)&stars[a]);
            if((1<<i)&stars[a])oldcost+=costs[i];
            for(int j=0;j<i;++j)if((variable[v^(1<<i)][j]&kept)&&(variable[v^(1<<j)][i]&kept)){
                conflicts[i]|=1<<j;conflicts[j]|=1<<i;
            }
        }
        int sum[256]={};
        for(int s=1;s<(1<<n);++s){
            int i=first(s),t=s^(1<<i);
            if(sum[t]<0||(t&conflicts[i])){sum[s]=-1;continue;}
            sum[s]=sum[t]+costs[i];int size=std::popcount(unsigned(s));
            if(size>degree[a]||(size==degree[a]&&sum[s]<oldcost))return;
        }
    }
    if(defect>best){best=defect;attaining=0;example=kept;}
    ++attaining;
}
#include "enumerate.hpp"
int main(int argc,char**argv){
    if(argc!=2)return 2;
    std::string word=argv[1];int blocks=word.size();
    for(int g=0;g<blocks;++g){
        int size=word[g]-'0';n+=size;
        for(int h=0;h<size;++h)block.push_back(g);
    }
    if(n>8)return 2;N=1<<n;
    std::map<std::vector<int>,int> vertex_ids;
    std::map<std::pair<int,int>,int> variable_ids;
    for(int v=0;v<N;++v){
        std::vector<int> sig(blocks);for(int i=0;i<n;++i)if(v&(1<<i))++sig[block[i]];
        auto [it,fresh]=vertex_ids.try_emplace(sig,vertex_ids.size());
        if(fresh){representative.push_back(v);multiplicity.push_back(0);}
        vertex_class.push_back(it->second);++multiplicity[it->second];
    }
    variable.assign(N,std::vector<Bits>(n));
    for(int v=0;v<N;++v)for(int i=0;i<n;++i){
        auto key=std::make_pair(block[i],vertex_class[v&~(1<<i)]);
        auto [it,inserted]=variable_ids.try_emplace(key,variable_ids.size());
        if(it->second>=63)return 2;
        variable[v][i]=one(it->second);
    }
    std::set<Bits> squares;
    for(int v=0;v<N;++v)for(int i=0;i<n;++i)for(int j=0;j<i;++j)
        squares.insert(variable[v][i]|variable[v][j]|variable[v^(1<<i)][j]|variable[v^(1<<j)][i]);
    rows.assign(squares.begin(),squares.end());int vars=variable_ids.size();
    incident.resize(vars);for(Bits row:rows)for(Bits r=row;r;r&=r-1)incident[first(r)].push_back(row);
    universe=one(vars)-1;
    visit(0,0);
    std::cout<<"blocks "<<word<<" vars "<<vars<<" nodes "<<nodes<<" maximal "<<maximal<<" positive "<<positive<<" maxStarD "<<best<<" attaining "<<attaining<<" example "<<std::hex<<example<<std::dec<<std::endl;
}
