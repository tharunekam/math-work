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


class CongruenceGroup {
    struct RowData {
        int c, d, s, t;
        std::array<Index,4> base, shift;
    };
    int p;
    std::vector<int> rowIndex;
    std::vector<RowData> rows;
    std::vector<std::uint8_t> height;
    int mod(int x) const { x %= p; return x<0 ? x+p : x; }

    // Euclidean coefficients for two nonnegative integers.
    static std::array<int,3> bezout(int a,int b) {
        if(!b)return {a,1,0};
        auto [g,v,w]=bezout(b,a%b);
        return {g,w,v-(a/b)*w};
    }
    Index pack(Matrix g) const {
        for(int& x:g)x=mod(x);
        auto [a,b,c,d]=g;
        int row=rowIndex[c*p+d];
        if(row<0)throw std::logic_error("imprimitive bottom row");
        const auto& R=rows[row];
        return row*p+mod(R.s*a+R.t*b);
    }
    Matrix unpack(Index v) const {
        const int u=v%p;
        const auto& R=rows[v/p];
        return {mod(R.t+u*R.c),mod(-R.s+u*R.d),R.c,R.d};
    }
    std::array<Index,4> right(Index v) const {
        const auto& R=rows[v/p];const Index u=v%p;
        std::array<Index,4> out;
        for(int i=0;i<4;i++) {
            const Index k=u+R.shift[i];
            out[i]=R.base[i]+(k>=static_cast<Index>(p)?k-p:k);
        }
        return out;
    }
    std::array<Index,8> bilateral(Index v) const {
        const auto r=right(v);
        const auto [a,b,c,d]=unpack(v);
        return {r[0],r[1],r[2],r[3],
                pack({-c,-d,a,b}),pack({c,d,-a,-b}),
                pack({a+c,b+d,c,d}),pack({a-c,b-d,c,d})};
    }

    Index orbitId(Index v) const {
        const auto [a,b,c,d]=unpack(v);
        if(a==d||mod(a+d)==0)return static_cast<Index>(height.size());
        const std::array<Matrix,4> orbit={Matrix{a,b,c,d},Matrix{a,-b,-c,d},
                                         Matrix{d,-b,-c,a},Matrix{d,b,c,a}};
        Index id=static_cast<Index>(height.size());
        for(auto w:orbit) {
            id=std::min(id,pack(w));
            for(int& t:w)t=-t;
            id=std::min(id,pack(w));
        }
        return id;
    }
    int offOrbits(const Frontier& layer,const Frontier& also={}) const {
        std::set<Index> ids;
        for(Index v:layer)ids.insert(orbitId(v));
        for(Index v:also)ids.insert(orbitId(v));
        ids.erase(static_cast<Index>(height.size()));
        return static_cast<int>(ids.size());
    }
    // A failed unconstrained inward matching is incompatible with the clustered
    // hypothesis if this search exhibits a single off-plane orbit within 14
    // true bilateral steps of two distinct other upper off-plane orbits.
    std::array<Index,6> triple(int d,const Frontier& layer,const Frontier& higher) const {
        std::set<Index> seeds;
        for(Index x:layer)seeds.insert(orbitId(x));
        for(Index x:higher)seeds.insert(orbitId(x));
        seeds.erase(static_cast<Index>(height.size()));
        for(Index root:seeds) {
            std::unordered_set<Index> seen{root};
            Frontier current{root}, next;
            std::array<Index,6> record{static_cast<Index>(d),root,0,0,0,0};
            int others=0;
            for(unsigned r=1;r<=14;r++) {
                next.clear();
                for(Index x:current)for(Index y:bilateral(x))if(seen.insert(y).second) {
                    next.push_back(y);
                    if(height[y]<d+1)continue;
                    const Index id=orbitId(y);
                    if(id==root||id==height.size()||(others&&id==record[2]))continue;
                    record[2+2*others]=id;record[3+2*others]=r;
                    if(++others==2)return record;
                }
                current.swap(next);
            }
        }
        throw std::logic_error("deficient rank with no close three-orbit witness");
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
    explicit CongruenceGroup(int n):p(n),rowIndex(n*n,-1) {
        for(int c=0;c<p;c++)for(int d=0;d<p;d++) {
            auto [g,s,t]=bezout(c,d);
            auto [h,v,w]=bezout(g,p);
            if(h!=1)continue;
            s=mod(s*v);t=mod(t*v);
            if(mod(s*c+t*d)!=1)throw std::logic_error("row Bezout");
            rowIndex[c*p+d]=static_cast<int>(rows.size());
            rows.push_back({c,d,s,t,{},{}});
        }
        for(auto& r:rows) {
            const int a=r.t,b=mod(-r.s),c=r.c,d=r.d;
            const std::array<Matrix,4> m={Matrix{b,-a,d,-c},Matrix{-b,a,-d,c},
                                          Matrix{a,a+b,c,c+d},Matrix{a,b-a,c,d-c}};
            for(int i=0;i<4;i++) {
                Index j=pack(m[i]);r.base[i]=j-j%p;r.shift[i]=j%p;
            }
        }
        std::uint64_t order=std::uint64_t(p)*p*p;
        int left=p;
        for(int q=2;q<=left;q++)if(left%q==0) {
            order=order/(q*q)*(q*q-1);
            while(left%q==0)left/=q;
        }
        if(std::uint64_t(p)*rows.size()!=order)throw std::logic_error("SL2 order");
        height.resize(order);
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
        std::vector<std::array<Index,6>> obstructions;
        const int k=offOrbits(current),h=offOrbits(last,current);
        const auto lastMatch=inward(current,d),previousMatch=inward(last,d-1);
        if((d>=4&&k<=2&&lastMatch<current.size())||(d>=5&&h<=2&&previousMatch<last.size()))
            throw std::logic_error("two-orbit comparison failed");
        if(d>=4 && lastMatch<current.size()) obstructions.push_back(triple(d,current,{}));
        if(d>=5 && previousMatch<last.size()) obstructions.push_back(triple(d-1,last,current));
        std::vector<std::array<std::size_t,4>> further;
        Frontier upper=current;
        upper.insert(upper.end(),last.begin(),last.end());
        for(int depth=d-2;depth>=4;--depth){
            Frontier layer;
            for(Index i=0;i<height.size();++i)if(height[i]==depth+1)layer.push_back(i);
            int orbits=offOrbits(layer,upper);
            if(orbits>2 && depth<d-3 && p>16)break;
            auto count=inward(layer,depth);
            if(orbits<=2 && count!=layer.size())throw std::logic_error("upper rank with at most two off-plane orbits failed");
            if(count<layer.size())obstructions.push_back(triple(depth,layer,upper));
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
        std::cout<<"],\"tripleObstructions\":[";
        for(std::size_t i=0;i<obstructions.size();++i) {
            const auto &z=obstructions[i];
            std::cout<<(i?",":"")<<'['<<z[0]<<','<<z[1]<<','<<z[2]<<','<<z[3]<<','<<z[4]<<','<<z[5]<<']';
        }
        std::cout<<"],\"profile\":[";
        for(std::size_t i=0;i<totals.size();i++)std::cout<<(i?",":"")<<totals[i];
        std::cout<<"]}"<<std::endl;
    }
};

int main(int argc,char**argv) {
    int start=argc>1?std::stoi(argv[1]):3;
    int stop=argc>2?std::stoi(argv[2]):377;
    for(int n=start;n<=stop;n+=2)CongruenceGroup(n).check();
}
