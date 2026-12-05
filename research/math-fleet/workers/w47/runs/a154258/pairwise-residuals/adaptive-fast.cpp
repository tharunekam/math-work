#include <algorithm>
#include <bit>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>

using IndexMask = std::uint64_t;
using Conditions = std::bitset<768>;
using Residue = std::pair<int,int>;
using Assignment = std::map<int,int>;

struct Node {
    std::vector<int> shifts;
    std::vector<std::tuple<int,int,int>> exceptions;
};

struct Search {
    int k, max_cost;
    std::vector<int> xs;
    std::vector<Residue> keys;
    std::map<Residue,int> index;
    std::map<int,Conditions> prime_masks;
    std::vector<std::vector<Conditions>> pair;
    std::vector<Node> nodes;
    std::map<Assignment,int> cache;

    Search(int target, int cost, std::vector<int> shifts)
            : k(target), max_cost(cost), xs(std::move(shifts)),
              pair(xs.size(),std::vector<Conditions>(xs.size())) {
        if(xs.size()>63) throw std::runtime_error("index capacity exceeded");
        for(size_t i=0;i<xs.size();i++) for(size_t j=i+1;j<xs.size();j++){
            int d=xs[j]-xs[i];
            for(int q=2;q<=d;q++) if(d%q==0){
                while(d%q==0) d/=q;
                if(q==2) continue;
                Residue r={q,xs[i]%q};
                if(!index.contains(r)){
                    int t=keys.size(); if(t>=768) throw std::runtime_error("condition capacity exceeded");
                    index[r]=t;keys.push_back(r);prime_masks[q].set(t);
                }
                pair[i][j].set(index.at(r));pair[j][i].set(index.at(r));
            }
        }
    }

    struct Option { int cost, neighbors, vertex; Conditions used; };
    bool clique(std::vector<int>& chosen, IndexMask avail, Conditions used,
            int limit, const Conditions& unknown, const std::vector<IndexMask>& graph,
            Conditions& answer){
        const int need=k-int(chosen.size());
        if(!need){answer=used;return true;}
        if(std::popcount(avail)<need) return false;
        std::vector<Option> options;
        for(auto m=avail;m;m&=m-1){
            int i=std::countr_zero(m);
            auto next=used;
            for(int j:chosen) next|=(pair[i][j]&unknown);
            auto cost=int(next.count());
            if(cost<=limit) options.push_back({cost,-std::popcount(graph[i]&avail),i,next});
        }
        if(int(options.size())<need) return false;
        std::sort(options.begin(),options.end(),[](const auto& a,const auto& b){
            return std::tie(a.cost,a.neighbors,a.vertex)<std::tie(b.cost,b.neighbors,b.vertex);
        });
        for(const auto& o:options){
            avail&=~(IndexMask(1)<<o.vertex);
            chosen.push_back(o.vertex);
            if(clique(chosen,avail&graph[o.vertex],o.used,limit,unknown,graph,answer))return true;
            chosen.pop_back();
        }
        return false;
    }

    int run(Assignment& fixed,const Conditions& active,const Conditions& determined,int depth){
        if(auto it=cache.find(fixed); it!=cache.end())return it->second;
        auto unknown=~determined;
        std::vector<IndexMask> graph(xs.size());
        for(size_t i=0;i<xs.size();i++) for(size_t j=i+1;j<xs.size();j++)
            if((pair[i][j]&active).none()){graph[i]|=IndexMask(1)<<j;graph[j]|=IndexMask(1)<<i;}
        std::vector<int> chosen;
        Conditions answer;
        bool ok=false;
        for(int cap=0;cap<=(depth?max_cost:0);cap++){
            if(clique(chosen,(IndexMask(1)<<xs.size())-1,{},cap,unknown,graph,answer)){ok=true;break;}
        }
        if(!ok)return -1;
        Node node;
        for(int i:chosen) node.shifts.push_back(xs[i]);
        std::sort(node.shifts.begin(),node.shifts.end());
        for(size_t t=0;t<keys.size();t++) if(answer[t]){
            auto [q,r]=keys[t];fixed[q]=r;
            auto next=active;next.set(t);
            int child=run(fixed,next,determined|prime_masks.at(q),depth-1);
            fixed.erase(q);
            if(child<0)return -1;
            node.exceptions.emplace_back(q,r,child);
        }
        int id=nodes.size();nodes.push_back(std::move(node));cache[fixed]=id;
        return id;
    }
};

int main(int argc,char** argv){
    if(argc!=4)return 2;
    int k=std::stoi(argv[1]),cost=std::stoi(argv[2]),depth=std::stoi(argv[3]);
    std::vector<int> xs;
    for(int x;std::cin>>x;)xs.push_back(x);
    Search s(k,cost,std::move(xs)); Assignment empty;
    int root=s.run(empty,{},{},depth);
    std::cerr<<"root="<<root<<" nodes="<<s.nodes.size()<<"\n";
    if(root<0)return 1;
    std::cout<<"{\"root\":"<<root<<",\"nodes\":[";
    bool first=true;
    for(auto& n:s.nodes){
        if(!first) std::cout<<",";
        first=false;
        std::cout<<"{\"shifts\":[";
        for(size_t i=0;i<n.shifts.size();i++)std::cout<<(i?",":"")<<n.shifts[i];
        std::cout<<"],\"exceptions\":[";
        for(size_t i=0;i<n.exceptions.size();i++){
            auto [p,r,j]=n.exceptions[i];
            std::cout<<(i?",":"")<<"["<<p<<","<<r<<","<<j<<"]";
        }
        std::cout<<"]}";
    }
    std::cout<<"]}\n";
}
