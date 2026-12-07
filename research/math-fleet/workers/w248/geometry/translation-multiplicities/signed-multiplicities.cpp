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

        using Hist=std::vector<int>;
        std::vector<Hist> raw(p,Hist(d+1)),gcdSheets(p+1,Hist(d+1));
        Hist unit(d+1),nonunit(d+1);
        for(Index i=0;i<height.size();i++)raw[rows[i/p].c][height[i]-1]++;
        auto unimodal=[](const Hist&h){
         bool fell=false;for(std::size_t k=1;k<h.size();k++){if(h[k]<h[k-1])fell=true;else if(fell && h[k]>h[k-1])return false;}return true;
        };
        std::vector<int> bad,gcdBad,shiftBad,offset(p);
        std::vector<long long> sumShifts(d+1);Hist unitHist,nonunitHist,firstUnitSheet;
        for(int c=0;c<p;c++){
         if(!unimodal(raw[c]))bad.push_back(c);
         if(firstUnitSheet.empty() && std::gcd(c,p)==1&&!unimodal(raw[c]))firstUnitSheet=raw[c];
         auto g=std::gcd(c,p);for(int j=0;j<=d;j++)gcdSheets[g][j]+=raw[c][j];
        }
        for(int g=1;g<=p;g++)if(p%g==0&&!unimodal(gcdSheets[g]))gcdBad.push_back(g);
        int phi=0;for(int j=0;j<p;j++)phi+=std::gcd(j,p)==1;
        const int global=int(std::max_element(totals.begin(),totals.end())-totals.begin());
        for(int k=0;k<p;k++){
         Hist h(d+1);
         for(int c=0;c<p;c++)if(std::gcd(c-k,p)==1)for(int j=0;j<=d;j++)h[j]+=raw[c][j];
         for(int j=0;j<=d;j++)sumShifts[j]+=h[j];
         if(!unimodal(h))shiftBad.push_back(k);
         offset[k]=int(std::max_element(h.begin(),h.end())-h.begin())-global;
         if(k==0){unitHist=h;nonunitHist=h;for(int j=0;j<=d;j++)nonunitHist[j]=int(totals[j])-h[j];}
        }
        for(int j=0;j<=d;j++)if(static_cast<std::size_t>(sumShifts[j])!=phi*totals[j])throw std::logic_error("translated unit sum");
        auto array=[](const Hist& h){std::cout<<'[';for(std::size_t i=0;i<h.size();i++)std::cout<<(i?",":"")<<h[i];std::cout<<']';};
        std::cout<<"{\"n\":"<<p<<",\"D\":"<<d<<",\"rawBad\":";array(bad);std::cout<<",\"divisorBad\":";array(gcdBad);
        std::cout<<",\"badShifts\":";array(shiftBad);std::cout<<",\"firstPeakOffsets\":";array(offset);
        std::cout<<",\"unit\":";array(unitHist);std::cout<<",\"nonunit\":";array(nonunitHist);
        if(!firstUnitSheet.empty()){std::cout<<",\"firstBadUnitSheet\":";array(firstUnitSheet);}
        std::cout<<"}"<<std::endl;
    }
};

int main(int argc,char**argv) {
    int start=argc>1?std::stoi(argv[1]):2;
    int stop=argc>2?std::stoi(argv[2]):200;
    for(int n=start;n<=stop;n++)CongruenceGroup(n).check();
}
