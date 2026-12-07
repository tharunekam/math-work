#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Matrix = std::array<int,4>;
using Index = std::uint32_t;
using Frontier = std::vector<Index>;

class PrimeGroup {
    int p;
    std::vector<int> inverse;
    std::vector<std::uint8_t> height;

    int mod(int x) const { x %= p; return x<0 ? x+p : x; }
    Index index(int c,int d,int k) const {
        return static_cast<Index>((c*p+d-1)*p+k);
    }
    Index pack(Matrix g) const {
        for(int& x:g) x=mod(x);
        return index(g[2],g[3],g[2] ? g[0] : g[1]);
    }
    Matrix unpack(Index v) const {
        int row=v/p+1, k=v%p, c=row/p, d=row%p;
        return c ? Matrix{k,mod((k*d-1)*inverse[c]),c,d} : Matrix{inverse[d],k,0,d};
    }

    // Literal right S,S^-1,T,T^-1 in signed, determinant-one coordinates.
    std::array<Index,4> right(Index v) const {
        const auto [a,b,c,d]=unpack(v);
        return {index(d,mod(-c),d ? b : mod(-a)),
                index(mod(-d),c,d ? mod(-b) : a),
                index(c,mod(d+c),c ? a : mod(b+a)),
                index(c,mod(d-c),c ? a : mod(b-a))};
    }
    std::array<Index,8> bilateral(Index v) const {
        const auto r=right(v);
        const auto [a,b,c,d]=unpack(v);
        return {r[0],r[1],r[2],r[3],
                pack({-c,-d,a,b}),pack({c,d,-a,-b}),
                pack({a+c,b+d,c,d}),pack({a-c,b-d,c,d})};
    }
    int offOrbits(const Frontier& layer,const Frontier& also={}) const {
        std::set<Index> ids;
        auto include=[&](Index v) {
            const auto [a,b,c,d]=unpack(v);
            if(a==d||mod(a+d)==0)return;
            std::array<Matrix,4> orbit={Matrix{a,b,c,d},Matrix{a,-b,-c,d},
                                        Matrix{d,-b,-c,a},Matrix{d,b,c,a}};
            Index representative=static_cast<Index>(height.size());
            for(auto w:orbit) {
                representative=std::min(representative,pack(w));
                for(int& t:w)t=-t;
                representative=std::min(representative,pack(w));
            }
            ids.insert(representative);
        };
        for(Index v:layer)include(v);
        for(Index v:also)include(v);
        return static_cast<int>(ids.size());
    }
    std::size_t inward(const Frontier& layer,int d) const {
        std::unordered_map<Index,Index> assigned;
        auto augment=[&](auto&& self,Index source,std::unordered_set<Index>& seen)->bool {
            for(Index y:bilateral(source)) {
                if(height[y]!=d || !seen.insert(y).second)continue;
                auto it=assigned.find(y);
                if(it==assigned.end()||self(self,it->second,seen)) {
                    assigned[y]=source; return true;
                }
            }
            return false;
        };
        for(Index x:layer) {
            std::unordered_set<Index> seen;
            augment(augment,x,seen);
        }
        std::set<Index> used;
        for(auto [y,x]:assigned) {
            if(height[y]!=d||height[x]!=d+1||!used.insert(x).second)
                throw std::logic_error("invalid marked matching");
            auto edges=bilateral(x);
            if(std::find(edges.begin(),edges.end(),y)==edges.end())
                throw std::logic_error("assignment is not a mark");
        }
        return assigned.size();
    }
public:
    explicit PrimeGroup(int prime):p(prime),inverse(p),height(static_cast<std::size_t>(p)*(p*p-1)) {
        inverse[1]=1;
        for(int i=2;i<p;i++)inverse[i]=mod(-(p/i)*inverse[p%i]);
    }
    void check() {
        Frontier current{pack({1,0,0,1})}, last, next;
        std::vector<std::size_t> totals{1};
        height[current.front()]=1;
        int d=0;
        while(true) {
            next.clear();
            for(Index x:current)for(Index y:right(x))if(!height[y]) {
                height[y]=d+2; next.push_back(y);
            }
            if(next.empty())break;
            totals.push_back(next.size());
            last.swap(current);current.swap(next);++d;
        }
        if(std::accumulate(totals.begin(),totals.end(),std::size_t(0))!=height.size())
            throw std::logic_error("group order");
        const int k=offOrbits(current),h=offOrbits(last,current);
        const auto lastMatch=inward(current,d),previousMatch=inward(last,d-1);
        if((k<=2&&lastMatch<current.size())||(h<=2&&previousMatch<last.size()))
            throw std::logic_error("two-orbit comparison failed");
        std::vector<std::array<std::size_t,4>> further;
        Frontier upper=current;
        upper.insert(upper.end(),last.begin(),last.end());
        if(h<=2) for(int depth=d-2;depth>=4;--depth){
            Frontier layer;
            for(Index i=0;i<height.size();++i)if(height[i]==depth+1)layer.push_back(i);
            int orbits=offOrbits(layer,upper);
            if(orbits>2)break;
            auto count=inward(layer,depth);
            if(count!=layer.size())throw std::logic_error("upper rank with at most two off-plane orbits failed");
            further.push_back({std::size_t(depth),layer.size(),count,std::size_t(orbits)});
            upper.insert(upper.end(),layer.begin(),layer.end());
        }
        std::cout<<"{\"n\":"<<p<<",\"order\":"<<height.size()<<",\"diameter\":"<<d
                 <<",\"terminal\":"<<current.size()<<",\"terminalMatched\":"<<lastMatch
                 <<",\"terminalOrbits\":"<<k<<",\"penultimate\":"<<last.size()
                 <<",\"penultimateMatched\":"<<previousMatch<<",\"topTwoOrbits\":"<<h
                 <<",\"furtherConditional\":[";
        for(std::size_t i=0;i<further.size();i++){
            const auto& a=further[i];
            std::cout<<(i?",":"")<<'['<<a[0]<<','<<a[1]<<','<<a[2]<<','<<a[3]<<']';
        }
        std::cout<<"],\"profile\":[";
        for(std::size_t i=0;i<totals.size();i++)std::cout<<(i?",":"")<<totals[i];
        std::cout<<"]}"<<std::endl;
    }
};
int main(int argc,char**argv) {
    const int first=argc>1?std::stoi(argv[1]):23,last=argc>2?std::stoi(argv[2]):378;
    for(int p=first;p<=last;p++) {
        bool prime=p>=2;for(int k=2;k*k<=p;k++)if(p%k==0)prime=false;
        if(prime)PrimeGroup(p).check();
    }
}
