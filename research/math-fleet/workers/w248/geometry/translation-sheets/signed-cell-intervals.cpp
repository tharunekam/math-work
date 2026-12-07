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
        if(std::accumulate(totals.begin(),totals.end(),std::size_t(0))!=height.size())
            throw std::logic_error("group order");

        if(d>=63)throw std::logic_error("height mask too large");
        std::unordered_map<Index,std::uint64_t> cells;
        for(Index v=0;v<height.size();v++){
            auto [a,b,c,e]=unpack(v);
            if(a==e||mod(a+e)==0)continue;
            const int divisor=std::gcd(c,p);
            const Index key=c*p+(a%divisor);
            cells[key]|=std::uint64_t(1)<<(height[v]-1);
        }
        int evenNonunitHoles=0;
        std::vector<std::array<int,3>> units;
        int peakMinimum=0,firstMaximum=d;
        for(auto [key,mask]:cells){
            int lo=__builtin_ctzll(mask),hi=63-__builtin_clzll(mask);
            std::uint64_t expected=((std::uint64_t(1)<<(hi-lo+1))-1)<<lo;
            int c=key/p;
            if(mask!=expected){
                if(p%2||std::gcd(c,p)==1)throw std::logic_error("discontinuous translation cell");
                evenNonunitHoles++;
            }
            if(c>p/2||std::gcd(c,p)!=1)continue;
            units.push_back({c,lo,hi});
            peakMinimum=std::max(peakMinimum,lo);firstMaximum=std::min(firstMaximum,hi);
        }
        std::sort(units.begin(),units.end());
        std::size_t strict=0;
        for(auto a:units)for(auto b:units)if(a[2]<b[1]){
            if(b[1]!=a[2]+1||(mod(a[0]-2*b[0])!=0&&mod(a[0]+2*b[0])!=0))
                throw std::logic_error("non-doubling gap");
            strict++;
        }
        if(strict>1||(p!=5&&strict))throw std::logic_error("unexpected extremal sheet gap");
        std::cout<<"{\"n\":"<<p<<",\"order\":"<<height.size()<<",\"diameter\":"<<d
                 <<",\"translationCells\":"<<cells.size()<<",\"unitSheets\":"<<units.size()
                 <<",\"maximumFirstRank\":"<<peakMinimum<<",\"minimumLastRank\":"<<firstMaximum
                 <<",\"evenNonunitHoleCells\":"<<evenNonunitHoles<<",\"strictPairs\":"<<strict<<",\"unitSupportProfile\":[";
        for(int j=0;j<=d;j++){
            auto count=std::count_if(units.begin(),units.end(),[&](auto x){return x[1]<=j&&j<=x[2];});
            std::cout<<(j?",":"")<<count;
        }
        std::cout<<"],\"unitIntervals\":[";
        for(std::size_t i=0;i<units.size();i++){
            auto e=units[i];std::cout<<(i?",":"")<<'['<<e[0]<<','<<e[1]<<','<<e[2]<<']';
        }
        std::cout<<"]}"<<std::endl;

    }
};

int main(int argc,char**argv) {
    int start=argc>1?std::stoi(argv[1]):2;
    int stop=argc>2?std::stoi(argv[2]):200;
    for(int n=start;n<=stop;n++)CongruenceGroup(n).check();
}
