#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = unsigned;
constexpr int n=18;
constexpr Mask all=(1u<<n)-1;
using Rows=std::array<Mask,n>;
int first(Mask s){return std::countr_zero(s);}
Mask bit(int i){return 1u<<i;}

struct Graph {
    std::array<Rows,n> link{};
    explicit Graph(const std::string& word) {
        std::size_t t=0;
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int k=j+1;k<n;k++) {
            if(word.at(t++)!='1')continue;
            link[i][j]|=bit(k);link[j][i]|=bit(k);
            link[i][k]|=bit(j);link[k][i]|=bit(j);
            link[j][k]|=bit(i);link[k][j]|=bit(i);
        }
        if(word.size()!=t)throw std::runtime_error("bad ordinary skeleton");
    }
};

struct Proof {
    const Graph &g;
    Rows out,inc{},blank{};
    std::array<Rows,n> obstruction{};
    std::unordered_map<Mask,bool> memo;
    unsigned nodes=0, limit;
    Proof(const Graph &g,const Rows &rows,unsigned limit):g(g),out(rows),limit(limit) {
        for(int i=0;i<n;i++) for(Mask s=out[i];s;s&=s-1) inc[first(s)]|=bit(i);
        for(int i=0;i<n;i++) {
            if((inc[i]&out[i])||(out[i]&bit(i))||(out[i]&~all))throw std::runtime_error("invalid arcs");
            blank[i]=all&~(inc[i]|out[i]);
        }
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
            obstruction[i][j]=g.link[i][j]&~(out[i]&out[j]);
    }
    bool contained(Mask s) const {
        for(Mask a=s;a;a&=a-1){
            int i=first(a);
            for(Mask b=s&blank[i]&~((bit(i)<<1)-1);b;b&=b-1){
                int j=first(b);
                if((blank[i]^blank[j])&s)return false;
                if((out[i]&inc[j]&s)&&(out[j]&inc[i]&s)){
                    Mask x=out[i]&inc[j]&s,y=out[j]&inc[i]&s;
                    for(;x;x&=x-1)if(blank[first(x)]&y)return false;
                }
            }
        }
        for(Mask a=s;a;a&=a-1){
            int i=first(a);
            for(Mask b=(s&blank[i])&~bit(i);b;b&=b-1){
                if(g.link[i][first(b)]&s&blank[i])return false;
            }
            // An ordinary triple in a complete multipartite graph has no
            // isolated vertex unless all three belong to one part.
            for(Mask b=out[i]&s;b;b&=b-1)if(g.link[i][first(b)]&out[i]&s)
                throw std::runtime_error("ordinary outgoing fork");
        }
        return true;
    }
    bool solve(Mask s){
        if(std::popcount(s)<=6)return true;
        if(auto it=memo.find(s);it!=memo.end())return it->second;
        if(++nodes>limit)return false;
        if(contained(s))return memo[s]=true;
        for(Mask a=s;a;a&=a-1){
            int i=first(a);
            for(Mask b=s&blank[i]&~((bit(i)<<1)-1);b;b&=b-1){
                int j=first(b);
                if((obstruction[i][j]&s)==0 && solve(s^bit(i)) && solve(s^bit(j)))
                    return memo[s]=true;
            }
        }
        return memo[s]=false;
    }
};

int main(int argc,char**argv){
    if(argc!=4)return 2;
    std::ifstream input(argv[1]);std::vector<Graph> graphs;std::string line;
    while(std::getline(input,line))graphs.emplace_back(line);
    if(graphs.size()!=823)return 3;
    const bool allRows=std::stoi(argv[2]);int limit=std::stoi(argv[3]);
    int id,index=0;Rows rows;std::map<std::string,int> counts;
    while(std::cin>>id){
        for(auto &v:rows)if(!(std::cin>>v))return 4;
        Proof p(graphs.at(id),rows,limit);
        bool complete=true;for(int i=0;i<n;i++)for(Mask a=p.blank[i];a;a&=a-1)
            if(p.blank[first(a)]!=p.blank[i])complete=false;
        bool orig=p.contained(all);
        if(allRows || (complete&&!orig)){
            bool yes=p.solve(all);
            std::cout<<index<<' '<<id<<' '<<complete<<' '<<orig<<' '<<yes<<' '<<p.nodes<<'\n';
            counts[std::to_string(complete)+std::to_string(orig)+std::to_string(yes)]++;
        }
        index++;
    }
    if(index!=32891)return 5;
    for(auto &[k,v]:counts)std::cerr<<k<<' '<<v<<'\n';
}
