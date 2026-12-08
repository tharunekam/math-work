// Exact enumeration of inclusion-maximal square-free translation-invariant cube graphs.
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

using Bits = std::uint64_t;
int n, q, nvars;
std::vector<int> col;
int id[16][8];
Bits variable[16][8];
std::vector<Bits> rows;
std::vector<std::vector<Bits>> incident;
Bits universe;
std::uint64_t nodes, complete, positive, stable;
int greatest = -99999;
Bits example;
bool verbose=false;
int first(Bits bits) {return std::countr_zero(bits);}
Bits one(int index) {return Bits(1) << index;}

void inspect(Bits kept) {
    ++complete;
    int degree[16]={}, chosen[16]={};
    int square_sum=0;
    for(int a=0;a<q;++a){
        for(int i=0;i<n;++i) if(kept&variable[a][i]) chosen[a]|=1<<i;
        degree[a]=std::popcount(unsigned(chosen[a]));
        int field=2*degree[a]-n;
        square_sum+=field*field;
    }
    const int defect=(square_sum-n*q)*(1<<n)/(8*q);
    if(defect>0) ++positive;
    if(defect<greatest) return;
    for(int a=0;a<q;++a){
        int conflicts[8]={}, costs[8]={}, old_cost=0;
        for(int i=0;i<n;++i){
            costs[i]=degree[a^col[i]]-bool(chosen[a]&(1<<i));
            if(chosen[a]&(1<<i))old_cost+=costs[i];
            for(int j=0;j<i;++j){
                if((kept&variable[a^col[i]][j])&&(kept&variable[a^col[j]][i])){
                    conflicts[i]|=1<<j;conflicts[j]|=1<<i;
                }
            }
        }
        int sum[256]={};
        for(int s=1;s<(1<<n);++s){
            int i=first(s),t=s^(1<<i);
            if(sum[t]<0||(t&conflicts[i])){sum[s]=-1;continue;}
            sum[s]=sum[t]+costs[i];int size=std::popcount(unsigned(s));
            if(size>degree[a]||(size==degree[a]&&sum[s]<old_cost))return;
        }
    }
    if(defect>greatest){greatest=defect;stable=0;example=kept;}
    ++stable;
    if(defect>0||verbose)std::cout<<"attain D "<<defect<<" kept "<<std::hex<<kept<<std::dec<<std::endl;
}

#include "enumerate.hpp"

int main(int argc,char**argv){
    if(argc<3)return 2;
    q=1<<std::atoi(argv[1]);std::string columns=argv[2];n=columns.size();
    if(q>16||n>8)return 2;
    for(char c:columns){col.push_back(c-'0');if(col.back()>=q)return 2;}
    for(int i=0;i<n;++i)for(int a=0;a<q;++a)if(a<=(a^col[i])){
        id[a][i]=id[a^col[i]][i]=nvars++;
    }
    if(nvars>=63)return 2;
    for(int a=0;a<q;++a)for(int i=0;i<n;++i)variable[a][i]=one(id[a][i]);
    std::set<Bits> distinct;
    for(int a=0;a<q;++a)for(int i=0;i<n;++i)for(int j=0;j<i;++j){
        distinct.insert(variable[a][i]|variable[a][j]|variable[a^col[i]][j]|variable[a^col[j]][i]);
    }
    rows.assign(distinct.begin(),distinct.end());incident.resize(nvars);
    for(Bits row:rows)for(Bits r=row;r;r&=r-1)incident[first(r)].push_back(row);
    universe=one(nvars)-1;
    visit(0,0);
    std::cout<<"cols "<<columns<<" vars "<<nvars<<" obstructions "<<rows.size()<<" nodes "<<nodes
             <<" maximal "<<complete<<" positive "<<positive<<" maxStarD "<<greatest
             <<" attaining "<<stable<<" example "<<std::hex<<example<<std::dec<<std::endl;
}
