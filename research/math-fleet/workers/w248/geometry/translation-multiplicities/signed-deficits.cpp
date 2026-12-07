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
constexpr int R=18;
using Hist=std::array<int,R+1>;
const std::vector<std::vector<Matrix>>& integral(){
 static auto all=[](){
  std::vector<std::vector<Matrix>> layers(R+1);
  Matrix e={1,0,0,1};std::set<Matrix> seen{e};layers[0].push_back(e);
  for(int r=0;r<R;r++)for(auto [a,b,c,d]:layers[r]){
   const Matrix nb[]={{a,a+b,c,c+d},{a,b-a,c,d-c},{b,-a,d,-c},{-b,a,-d,c}};
   for(auto y:nb)if(seen.insert(y).second)layers[r+1].push_back(y);
  }return layers;
 }();return all;
}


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

        std::vector<Hist> rawFinite(p),rawInfinite(p),rowFinite(p*p),rowInfinite(p*p);
        for(int r=0;r<=R;r++)for(const auto& g:integral()[r]){
         int c=mod(g[2]),k=c*p+mod(g[3]);rawInfinite[c][r]++;rowInfinite[k][r]++;
        }
        for(Index i=0;i<height.size();i++){
         int r=height[i]-1;if(r>R)continue;
         const auto& v=rows[i/p];
         rawFinite[v.c][r]++;rowFinite[v.c*p+v.d][r]++;
        }
        std::size_t inequalities=0;int strict=0;
        auto test=[&](const auto& fin,const auto& inf){
         for(std::size_t k=0;k<fin.size();k++){
          int last=0;for(int r=0;r<=R;r++){
           int now=inf[k][r]-fin[k][r];
           if(now<last)throw std::logic_error("a coordinate deficit decreased");
           strict+=now>last;last=now;inequalities++;
          }
         }
        };test(rawFinite,rawInfinite);test(rowFinite,rowInfinite);
        std::cout<<"{\"n\":"<<p<<",\"R\":"<<R<<",\"signedOrder\":"<<height.size()
                 <<",\"tested\":"<<inequalities<<",\"strictDeficitIncrements\":"<<strict<<"}"<<std::endl;
    }
};

int main(int argc,char**argv) {
    int start=argc>1?std::stoi(argv[1]):2;
    int stop=argc>2?std::stoi(argv[2]):200;
    for(int n=start;n<=stop;n++)CongruenceGroup(n).check();
}
