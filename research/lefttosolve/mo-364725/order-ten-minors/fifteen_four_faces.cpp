// Complete a binary sixteen-tetrahedron cycle with one four-valent triangle.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>
using Bits=unsigned __int128;
int bitcount(Bits x){return std::popcount(std::uint64_t(x))+std::popcount(std::uint64_t(x>>64));}
int first(Bits x){auto lo=std::uint64_t(x);return lo?std::countr_zero(lo):64+std::countr_zero(std::uint64_t(x>>64));}
int sign(unsigned top,unsigned row){return std::popcount(row&((top^row)-1))%2?-1:1;}
struct Search {
    std::array<unsigned,84> triangles{}; std::array<unsigned,126> tetra{};
    std::array<Bits,126> masks{};
    std::array<std::vector<int>,84> cofaces;
    std::vector<int> cells;
    int sigma=15, singles=0;
    std::uint64_t nodes=0,terminals=0,dep=0,unit=0,torsion=0,unresolved=0;

    void inspect(){
        ++terminals;
        std::vector<unsigned> H;
        for(int j:cells)if(tetra[j]!=unsigned(sigma))H.push_back(tetra[j]);
        if(H.size()!=15)std::abort();
        std::array<std::vector<std::pair<int,int>>,15> graph;
        std::vector<std::pair<unsigned,std::vector<int>>> special;
        for(auto r:triangles){
            std::vector<int> support;
            for(int j=0;j<15;j++)if((H[j]&r)==r)support.push_back(j);
            if((r&sigma)==r){
                if(support.size()==3)special.emplace_back(r,support);
                else if(support.size()!=1)std::abort();
                continue;
            }
            if(support.empty())continue;
            if(support.size()!=2)std::abort();
            int a=support[0],b=support[1],s=-sign(H[a],r)*sign(H[b],r);
            graph[a].emplace_back(b,s);graph[b].emplace_back(a,s);
        }
        if(special.size()!=unsigned(4-singles))std::abort();
        std::array<int,15> orientation{};
        std::vector<int> queue{0};orientation[0]=1;bool balanced=true;
        for(unsigned i=0;i<queue.size();i++)for(auto [b,s]:graph[queue[i]]){
            int expected=s*orientation[queue[i]];
            if(!orientation[b]){orientation[b]=expected;queue.push_back(b);}
            else if(orientation[b]!=expected)balanced=false;
        }
        if(queue.size()!=15){++dep;return;}
        auto path=[&](auto&& self,int a,int b,int product,unsigned seen,int wanted)->bool{
            if(a==b)return product==wanted;
            for(auto [v,s]:graph[a])if(!(seen>>v&1)&&self(self,v,b,product*s,seen|(1u<<v),wanted))return true;
            return false;
        };
        for(const auto& [root,endpoints]:special)for(int a:endpoints)for(int b:endpoints)if(a<b){
            if(path(path,a,b,1,1u<<a,-sign(H[a],root)*sign(H[b],root))){++unit;return;}
        }
        if(balanced){++torsion;return;}
        ++unresolved;
        if(unresolved<=30){std::cout<<"unresolved b="<<singles;for(auto t:H)std::cout<<' '<<t;std::cout<<'\n';}
    }
    void fill(Bits pending,Bits saturated){
        ++nodes;const int left=16-cells.size();
        if(!pending){if(!left)inspect();return;}
        if(bitcount(pending)>4*left)return;
        const int r=first(pending);
        for(int col:cofaces[r]){
            Bits M=masks[col];
            if(M&saturated)continue;
            bool used=false;for(int c:cells)if(c==col){used=true;break;}
            if(used)continue;
            cells.push_back(col);fill(pending^M,saturated|(pending&M));cells.pop_back();
        }
    }
    void run(){
        int i=0,j=0;
        for(unsigned m=0;m<512;m++){if(std::popcount(m)==3)triangles[i++]=m;if(std::popcount(m)==4)tetra[j++]=m;}
        for(int c=0;c<126;c++)for(int r=0;r<84;r++)if((tetra[c]&triangles[r])==triangles[r]){
            masks[c]|=Bits(1)<<r;cofaces[r].push_back(c);
        }
        for(singles=0;singles<=3;singles++){
            nodes=terminals=dep=unit=torsion=unresolved=0;cells={0};
            auto choose=[&](auto&& self,int i)->void{
                if(i==4){
                    std::array<int,84> d{};
                    for(int c:cells)for(Bits m=masks[c];m;m&=m-1)++d[first(m)];
                    Bits closed=0,odd=0;
                    for(int r=0;r<84;r++){
                        if((triangles[r]&sigma)==triangles[r])closed|=Bits(1)<<r;
                        else if(d[r]>2)return;
                        else if(d[r]==2)closed|=Bits(1)<<r;
                        else if(d[r]==1)odd|=Bits(1)<<r;
                    }
                    fill(odd,closed);return;
                }
                unsigned ridge=sigma^(1u<<i);int n=i<singles?1:3;
                for(unsigned subset=1;subset<32;subset++)if(std::popcount(subset)==n){
                    if(i==0 && subset!=((1u<<n)-1))continue;
                    for(int w=0;w<5;w++)if(subset>>w&1){
                        unsigned t=ridge|(1u<<(w+4));
                        cells.push_back(std::find(tetra.begin(),tetra.end(),t)-tetra.begin());
                    }
                    self(self,i+1);cells.resize(cells.size()-n);
                }
            };
            choose(choose,0);
            std::cout<<"single "<<singles<<" nodes "<<nodes<<" terminal_cycles "<<terminals<<" dependent "<<dep
                     <<" physical_tree_units "<<unit<<" mod3_singular "<<torsion<<" unresolved "<<unresolved<<"\n";
        }
    }
};
int main(){Search{}.run();}
