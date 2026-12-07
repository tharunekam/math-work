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
public:
    explicit CongruenceGroup(int n,const Matrix& tmat):p(n),rowIndex(n*n,-1) {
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
            const auto [A,B,C,D]=tmat;
            const std::array<Matrix,4> m={Matrix{b,-a,d,-c},Matrix{-b,a,-d,c},
                Matrix{a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D},
                Matrix{a*D-b*C,-a*B+b*A,c*D-d*C,-c*B+d*A}};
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
        Frontier current{pack({1,0,0,1})}, next;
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
            current.swap(next);++d;
        }
        auto count=std::accumulate(totals.begin(),totals.end(),std::size_t(0));
        std::size_t blocked=0,c0=0,c2=0,rotHi=0;std::unordered_set<Index> yr;
        std::array<int,4> witness{};
        for(auto x:current){auto ns=right(x);bool rr=false;for(int i=0;i<2;i++)if(height[ns[i]]==d){yr.insert(ns[i]);rr=true;}
            if(rr){rotHi++;continue;}blocked++;int clean=0;
            for(int i=2;i<4;i++)if(height[ns[i]]==d){auto pp=right(ns[i]);if(height[pp[0]]!=d+1&&height[pp[1]]!=d+1)clean++;}
            c2+=clean==2;if(clean==0){c0++;witness=unpack(x);}
        }
        std::cout<<"{\"n\":"<<p<<",\"order\":"<<count<<",\"full\":"<<(count==height.size()?"true":"false")<<",\"sphere\":[";
        for(size_t i=0;i<totals.size();++i){if(i)std::cout<<',';std::cout<<totals[i];}
        std::cout<<"],\"blocked\":"<<blocked<<",\"c0\":"<<c0<<",\"c2\":"<<c2<<",\"rotationSurplus\":"<<int(yr.size())-int(rotHi)<<",\"witness\":["<<witness[0]<<','<<witness[1]<<','<<witness[2]<<','<<witness[3]<<"]}\n";
    }
};
int main(int argc,char** argv){if(argc!=6)return 1;CongruenceGroup g(std::stoi(argv[1]),Matrix{std::stoi(argv[2]),std::stoi(argv[3]),std::stoi(argv[4]),std::stoi(argv[5])});g.check();}
