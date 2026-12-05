// Finite two-colour triple Ramsey experiments using translation-orbit orientation blocks.
// Compile with: c++ -O3 -std=c++17 cyclic_search.cpp -o cyclic_search
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <vector>

using Triple = std::array<int,3>;
struct Group { int set, size = 0, positive = 0; };
struct TestSet { int conflicts, weight; };
struct Geometry {
    int n, k, block_count = 0, rainbow = 0;
    std::vector<Triple> triples;
    std::map<Triple,int> index;
    std::vector<int> block, gauge, variables, signs;
    std::vector<std::vector<int>> incidents;
    std::vector<Group> groups;
    std::vector<TestSet> subsets;
    int score = 0;

    Geometry(int n, int k): n(n), k(k) {
        std::map<Triple,int> blocks;
        for (int a=0;a<n;++a) for (int b=a+1;b<n;++b) for (int c=b+1;c<n;++c) {
            Triple t={a,b,c}, canon=t;
            for (int d=1;d<n;++d) {
                Triple shift={(a+d)%n,(b+d)%n,(c+d)%n};
                std::sort(shift.begin(),shift.end()); canon=std::min(canon,shift);
            }
            int id=triples.size();index[t]=id;triples.push_back(t);
            auto existing=blocks.find(canon);
            if (existing==blocks.end()) {blocks[canon]=block_count++;gauge.push_back(id);}
            else variables.push_back(id);
            block.push_back(blocks[canon]);
        }
        signs.resize(triples.size());incidents.resize(triples.size());
        std::vector<int> vertices;
        add_subsets(0, vertices);
    }
    void add_subsets(int start, std::vector<int>& vertices) {
        if (int(vertices.size()) != k) {
            for(int x=start;x<=n-k+int(vertices.size());++x) {
                vertices.push_back(x); add_subsets(x+1,vertices); vertices.pop_back();
            }
            return;
        }
        std::map<int,std::vector<int>> by_block;
        for(int a=0;a<k;++a)for(int b=a+1;b<k;++b)for(int c=b+1;c<k;++c) {
            int i=index.at({vertices[a],vertices[b],vertices[c]});by_block[block[i]].push_back(i);
        }
        int sid=subsets.size(),t=k*(k-1)*(k-2)/6;
        subsets.push_back({0,1 << (t-int(by_block.size()))});
        if(int(by_block.size())==t)++rainbow;
        score+=subsets.back().weight;
        for(const auto& [id, group]:by_block) if(group.size()>1) {
            int gid=groups.size();groups.push_back({sid,int(group.size()),0});
            for(int i:group)incidents[i].push_back(gid);
        }
    }
    int flip(int i) {
        int old=score,step=signs[i]?-1:1;
        for(int id:incidents[i]) {
            auto& g=groups[id];auto& s=subsets[g.set];
            bool was=g.positive>0&&g.positive<g.size;
            g.positive+=step;bool is=g.positive>0&&g.positive<g.size;
            if(was==is)continue;
            if(s.conflicts==0)score-=s.weight;
            s.conflicts+=int(is)-int(was);
            if(s.conflicts==0)score+=s.weight;
        }
        signs[i]^=1;return score-old;
    }
};
int main(int argc,char** argv) {
    if(argc!=7) {std::cerr<<"usage: N K restarts iterations seed exact_0_or_1\n";return 1;}
    int n=std::atoi(argv[1]),k=std::atoi(argv[2]),restarts=std::atoi(argv[3]),steps=std::atoi(argv[4]);
    std::mt19937 rng(std::stoul(argv[5]));bool exact=std::atoi(argv[6]);
    if(n<k||k<4||k>5||n>30||restarts<=0||steps<=0)return 2;
    Geometry data(n,k);int best=data.score;auto witness=data.signs;
    auto remember=[&](){if(data.score<best){best=data.score;witness=data.signs;}};
    std::uint64_t tested=0;
    if(exact) {
        if(data.variables.size()>27)return 3;
        std::uint64_t total=std::uint64_t(1)<<data.variables.size();tested=total;
        for(std::uint64_t j=1;j<total;++j){data.flip(data.variables[__builtin_ctzll(j)]);remember();}
    } else {
        for(int start=0;start<restarts;++start) {
            for(int i:data.variables)if(rng()&1)data.flip(i);
            remember();
            double base=std::max(2.0, double(data.score-data.rainbow)/double(data.triples.size()));
            for(int step=0;step<steps;++step) {
                int id=data.variables[rng()%data.variables.size()],delta=data.flip(id);
                double progress=double(step)/double(steps), temperature=base*std::pow(0.012,progress);
                if(delta>0&&double(rng())/4294967296.0>=std::exp(-delta/temperature))data.flip(id);
                else remember();
                ++tested;
                if(best==data.rainbow)break;
            }
            if(best==data.rainbow)break;
        }
    }
    std::cout<<"{\"n\":"<<n<<",\"k\":"<<k<<",\"blocks\":"<<data.block_count
      <<",\"subsets\":"<<data.subsets.size()<<",\"rainbow_lower_units\":"<<data.rainbow
      <<",\"minimum_found_units\":"<<best<<",\"denominator\":"<<(1<<(k*(k-1)*(k-2)/6-1))
      <<",\"tested\":"<<tested<<",\"globally_exhaustive\":"<<(exact?"true":"false")<<",\"signs\":\"";
    for(int x:witness)std::cout<<x;std::cout<<"\"}\n";
}
