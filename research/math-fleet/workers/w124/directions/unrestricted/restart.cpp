#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <string>
#include <vector>
using Mask = unsigned __int128;
using Row = std::array<int,6>;
using Design = std::vector<Row>;
using Graph = std::array<Mask,66>;
constexpr Mask bit(int v) {return Mask(1)<<v;}
constexpr Mask universe=bit(66)-1;
int pop(Mask m){return std::popcount(uint64_t(m))+std::popcount(uint64_t(m>>64));}
int low(Mask m){return uint64_t(m)?std::countr_zero(uint64_t(m)):64+std::countr_zero(uint64_t(m>>64));}
void reserve(Graph &g,const Row &r){
    for(int i=0;i<6;i++) for(int j=0;j<i;j++){
        if(!(g[r[i]]&bit(r[j])))throw std::runtime_error("repeated pair");
        g[r[i]]^=bit(r[j]);g[r[j]]^=bit(r[i]);
    }
}
void cliques(const Graph &g, Mask available, Row &r, int depth,Design &out){
    while(pop(available)>=6-depth){
        int p=low(available);available^=bit(p);r[depth]=p;
        if(depth==5)out.push_back(r);else cliques(g,available&g[p],r,depth+1,out);
    }
}
bool compatible(const Row &a,const Row &b){
    int hits=0;int i=0,j=0;
    while(i<6 && j<6){
        if(a[i]<b[j])++i;
        else if(b[j]<a[i])++j;
        else{++i;++j;if(++hits==2)return false;}
    }
    return true;
}
void bestSelection(const Design &c,const std::vector<int> &available,std::vector<int> &now,std::vector<int> &best){
    if(now.size()>best.size())best=now;
    for(size_t i=0;i<available.size();++i){
        if(now.size()+available.size()-i<=best.size())return;
        int k=available[i];std::vector<int> next;
        for(size_t j=i+1;j<available.size();++j)if(compatible(c[k],c[available[j]]))next.push_back(available[j]);
        now.push_back(k);bestSelection(c,next,now,best);now.pop_back();
    }
}
void save(const Design &d,const std::string &prefix,int iter){
    std::ofstream out(prefix+"-"+std::to_string(d.size())+".txt");
    for(auto &r:d){for(int i=0;i<6;i++)out<<(i?" ":"")<<r[i]+1;out<<"\n";}
    std::cout<<iter<<" "<<d.size()<<"\n"<<std::flush;
}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    std::ifstream input(argv[1]);int seed=std::stoi(argv[2]),iterations=std::stoi(argv[3]);std::string prefix=argv[4];
    Design rows;Row r;
    while(input>>r[0]){
        for(int i=1;i<6;i++)if(!(input>>r[i]))return 3;
        for(int &x:r){if(x<1||x>66)return 3;--x;}
        std::sort(r.begin(),r.end());rows.push_back(r);
    }
    if(rows.size()<26)return 4;
    Design current=rows,best=rows;std::mt19937 rng(seed);uint64_t examined=0;
    for(int iter=0;iter<iterations;++iter){
        std::vector<int> choices;
        for(size_t j=0;j<current.size();j++)if(current[j][2]>=13)choices.push_back(j);
        std::shuffle(choices.begin(),choices.end(),rng);
        unsigned erased=3+rng()%13;
        std::set<int> drop(choices.begin(),choices.begin()+erased);
        Graph g;for(int i=0;i<66;i++)g[i]=universe^bit(i);
        Design retained;
        for(size_t j=0;j<current.size();j++)if(!drop.count(j)){reserve(g,current[j]);retained.push_back(current[j]);}
        Design candidates;cliques(g,universe,r,0,candidates);examined+=candidates.size();
        std::shuffle(candidates.begin(),candidates.end(),rng);
        std::vector<int> avail(candidates.size()),picked,selection;
        for(size_t i=0;i<avail.size();i++)avail[i]=i;
        bestSelection(candidates,avail,picked,selection);
        for(int i:selection)retained.push_back(candidates[i]);
        if(retained.size()<current.size())throw std::runtime_error("original extension missing");
        current=std::move(retained);
        if(current.size()>best.size()){best=current;save(best,prefix,iter);}
        if(iter%1700==1699){
            current=best;
            unsigned kicks=2+rng()%4;
            while(kicks){
                size_t idx=rng()%current.size();
                if(current[idx][2]<13)continue;
                current.erase(current.begin()+idx);--kicks;
            }
        }
    }
    std::cout<<"examined "<<examined<<" best "<<best.size()<<"\n";
}
