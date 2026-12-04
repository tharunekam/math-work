// Exact disjoint upward crossings of the balanced price threshold.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using Count = unsigned __int128;
using Pair = std::pair<int,int>;
std::string decimal(Count x){
    std::string s;
    do { s.push_back('0'+x%10); x/=10; } while(x);
    std::reverse(s.begin(),s.end());
    return s;
}

struct Node {
    Pair delta;
    std::array<int,2> child{-1,-1};
    Pair odd_cost{};
    int min_depth=0;
};

struct Layer {
    explicit Layer(std::size_t size):counts(size){}
    void add(int key, Count count) {
        if(!counts[key]) active.push_back(key);
        counts[key]+=count;
    }
    void clear() {
        for(int x:active)counts[x]=0;
        active.clear();
    }
    std::vector<Count> counts;
    std::vector<int> active;
};

int main(int argc,char**argv) {
    if(argc!=8) return 2;
    const int a=std::stoi(argv[1]), d=std::stoi(argv[2]), ml=std::stoi(argv[3]),
        mh=std::stoi(argv[4]), w0=std::stoi(argv[5]), w1=std::stoi(argv[6]),
        verify=std::stoi(argv[7]);
    if(a<1||a>=d||std::gcd(a,d)!=1||ml<2||ml>mh||w0<1||w0>w1||w1>127)return 2;
    const int b=d-a, stride=w1+2, square=stride*stride;
    auto price=[&](Pair cost){return a*cost.first+b*cost.second;};
    auto lex=[&](Pair cost){return Pair(price(cost),cost.first-cost.second);};
    std::map<Pair,int> ids;
    std::vector<Node> nodes;
    auto intern=[&](Pair x,int depth){
        auto [it,added]=ids.try_emplace(x,static_cast<int>(nodes.size()));
        if(added)nodes.push_back({x,{-1,-1},{},depth});
        return it->second;
    };
    intern({1,0},0);
    for(std::size_t i=0;i<nodes.size();++i){
        auto delta=nodes[i].delta;
        const int depth=nodes[i].min_depth;
        if(depth==w1)continue;
        const Pair e{1,0},r{delta.first,delta.second+1};
        auto k=lex(e)<=lex(r)?e:r;
        auto even=intern(k,depth+1);
        auto odd=intern({delta.first-k.first,delta.second-k.second},depth+1);
        nodes[i].child={even,odd};
        nodes[i].odd_cost=k;
    }
    // Maximum remaining absolute price increment from each relative state.
    std::vector<std::vector<int>> ext(w1+1,std::vector<int>(nodes.size()));
    for(int t=1;t<=w1;++t)for(std::size_t i=0;i<nodes.size();++i){
        auto& node=nodes[i];
        if(node.min_depth+t>w1)continue;
        ext[t][i]=std::max(ext[t-1][node.child[0]],
                          price(node.odd_cost)+ext[t-1][node.child[1]]);
    }
    if(ext[w1][0]<d*ml) return 0;
    Layer current(nodes.size()*square),next(nodes.size()*square);
    current.add(0,1);
    std::vector<Count> results(mh+1);
    for(int w=1;w<=w1;++w){
        next.clear();
        for(int key:current.active){
            const int id=key/square, p=(key%square)/stride, n=key%stride;
            const auto& node=nodes[id];
            for(int bit=0;bit<2;++bit){
                const int child=node.child[bit];
                const int pp=p+(bit?node.odd_cost.first:0), nn=n+(bit?node.odd_cost.second:0);
                const int v=a*pp+b*nn;
                if(!verify && (v>d*mh || v+ext[w1-w][child]<d*ml))continue;
                if(pp<0||nn<0||pp+nn>w+1||child<0)throw std::runtime_error("invalid signed optimum");
                next.add(child*square+pp*stride+nn,current.counts[key]);
            }
        }
        std::swap(current,next);
        if(w>=w0||verify){
            std::fill(results.begin(),results.end(),0);
            Count mass=0;
            for(int key:current.active){
                const int p=(key%square)/stride,n=key%stride;
                const int v=a*p+b*n;
                const Count count=current.counts[key];
                mass+=count;
                if(v>=d*ml&&v<=d*mh&&v%d==0&&p>n)results[v/d]+=count;
            }
            if(verify&&mass!=(Count(1)<<w))throw std::runtime_error("unpruned mass mismatch");
            if(w>=w0)for(int m=ml;m<=mh;++m)if(results[m])
                std::cout<<a<<' '<<d<<' '<<m<<' '<<w<<' '<<decimal(results[m])<<'\n';
        }
        if(current.active.empty())break;
    }
}
