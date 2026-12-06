#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <queue>
#include <stdexcept>
#include <utility>
#include <vector>
#include <gmpxx.h>
using Z = mpz_class;
using Count = std::uint64_t;
using Histogram = std::vector<std::pair<Z,Count>>;
Histogram distribution(const std::vector<Z>& fib, unsigned d, unsigned phase, const Z& p, bool square) {
    std::map<Z,Count> counts;
    for(unsigned i=0;i<d;++i){
        Z v=fib[6*i+phase];
        if(square)v=(v*v)%p;
        ++counts[v];
    }
    return {counts.begin(),counts.end()};
}
struct Cursor {
    Z x;
    Count xweight;
    const Histogram* ys;
    std::size_t position, remaining;
};
struct Node { Z value; std::size_t cursor; };
struct Later { bool operator()(const Node& a,const Node& b)const{
    if(a.value!=b.value)return a.value>b.value;
    return a.cursor>b.cursor;
}};
void search(const Z& p,unsigned d,unsigned parity) {
    std::vector<Z> fib(6*d);
    fib[0]=0;fib[1]=1;
    for(std::size_t i=2;i<fib.size();++i)fib[i]=(fib[i-1]+fib[i-2])%p;
    const unsigned phases[2][4][2]={{{0,2},{2,0},{0,4},{4,0}},{{2,2},{2,4},{4,2},{4,4}}};
    std::array<Histogram,4> xs,ys;
    for(unsigned g=0;g<4;++g){
        xs[g]=distribution(fib,d,phases[parity][g][0],p,false);
        ys[g]=distribution(fib,d,phases[parity][g][1],p,true);
    }
    std::vector<Cursor> cursors;
    std::priority_queue<Node,std::vector<Node>,Later> heap;
    auto put=[&](std::size_t j){
        const auto& c=cursors[j];
        Z y=c.x+(*c.ys)[c.position].first;
        if(y>=p)y-=p;
        heap.push({std::move(y),j});
    };
    for(unsigned g=0;g<4;++g){
        for(const auto& [x,w]:xs[g]){
            Z lower=p-x;
            auto start=std::lower_bound(ys[g].begin(),ys[g].end(),lower,[](const auto& y,const Z& bound){return y.first<bound;});
            std::size_t index=start==ys[g].end()?0:std::size_t(start-ys[g].begin());
            cursors.push_back({x,w,&ys[g],index,ys[g].size()});
            put(cursors.size()-1);
        }
    }
    Count mass=0,distinct=0,maximum=0,ties=0,squares=0;
    Z arg=0;
    while(!heap.empty()){
        Z value=heap.top().value;
        Count count=0;
        do{
            std::size_t j=heap.top().cursor;heap.pop();
            Cursor& c=cursors[j];count+=c.xweight*(*c.ys)[c.position].second;
            if(--c.remaining){c.position=(c.position+1)%c.ys->size();put(j);}
        }while(!heap.empty() && value==heap.top().value);
        ++distinct;mass+=count;squares+=count*count;
        if(count>maximum){maximum=count;arg=value;ties=1;}else if(count==maximum)++ties;
    }
    if(mass!=4ULL*d*d)throw std::runtime_error("lost positions");
    std::cout << p << " " << parity << " " << mass << " " << distinct << " " << maximum << " " << arg << " " << ties << " " << squares << "\n";
}
int main(int argc,char**argv){
    if(argc<3)throw std::runtime_error("expected width and moduli");
    unsigned d=std::stoul(argv[1]);
    if(!d||d>4096)throw std::runtime_error("width unsupported");
    for(int i=2;i<argc;i++)for(unsigned side=0;side<2;side++)search(Z(argv[i]),d,side);
}
