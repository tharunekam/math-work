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

using I64=long long;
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
    void check(int m) {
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

        if(p%m)throw std::logic_error("m must divide n");
        auto md=[m](int z){z%=m;return z<0?z+m:z;};
        std::vector<int> key(m*m,-1),rep;
        for(int c=0;c<m;c++)for(int e=0;e<m;e++)if(std::gcd(std::gcd(c,e),m)==1&&key[c*m+e]<0){
         int j=rep.size();rep.push_back(c*m+e);
         for(int s=0;s<m;s++)if(std::gcd(s,m)==1)key[md(c*s)*m+md(e*s)]=j;
        }
        const int count=rep.size(),root=key[1];std::vector<std::array<int,4>> rownext(count),child(count);
        for(int j=0;j<count;j++){
         int c=rep[j]/m,e=rep[j]%m;
         rownext[j]={key[e*m+md(-c)],key[md(-e)*m+c],key[c*m+md(c+e)],key[c*m+md(e-c)]};
         child[j].fill(-1);
        }
        std::vector<int> parent(count,-1),depth(count),subtree(count,1),q{root};
        parent[root]=root;
        for(std::size_t i=0;i<q.size();i++){
         int j=q[i];for(int s=0;s<4;s++){int k=rownext[j][s];if(parent[k]>=0)continue;
          parent[k]=j;depth[k]=depth[j]+1;child[j][s]=k;q.push_back(k);
         }
        }
        if(int(q.size())!=count)throw std::logic_error("projective row graph disconnected");
        for(int i=count-1;i>0;i--)subtree[parent[q[i]]]+=subtree[q[i]];
        auto dir=[&](Index x){auto&v=rows[x/p];return key[(v.c%m)*m+v.d%m];};
        std::vector<int> recv(height.size());std::vector<std::size_t> good(d+1);
        long long moved=0,radialAbs=0,rankTransport=0;
        for(Index x=0;x<height.size();x++){
         int j=dir(x),stay=count-1;auto nb=right(x);if(j!=root)good[height[x]-1]++;
         for(int s=0;s<4;s++){int k=child[j][s];if(k<0)continue;
          if(dir(nb[s])!=k||depth[k]!=depth[j]+1)throw std::logic_error("lifted tree step");
          stay-=subtree[k];recv[nb[s]]+=subtree[k];moved+=subtree[k];
          radialAbs+=subtree[k]*std::abs(int(height[nb[s]])-int(height[x]));
         }
         if(stay<0)throw std::logic_error("negative stay");
         recv[x]+=stay;
        }
        for(Index x=0;x<height.size();x++)if(recv[x]!=(dir(x)==root?0:count))throw std::logic_error("unbalanced true signed coupling");
        long long expected=I64(height.size()/count)*std::accumulate(depth.begin(),depth.end(),0LL);
        if(moved!=expected||radialAbs>moved)throw std::logic_error("incorrect flow cost");
        long long base=0,target=0,oldbase=0,oldtarget=0;
        for(int j=0;j<=d;j++){
         base+=(count-1)*I64(totals[j]);target+=count*I64(good[j]);
         if(base<oldtarget||target<oldbase)throw std::logic_error("one-step quantile bound");
         rankTransport+=std::llabs(base-target);oldbase=base;oldtarget=target;
        }
        if(base!=target||rankTransport>radialAbs)throw std::logic_error("rank transport");
        std::cout<<"{\"n\":"<<p<<",\"m\":"<<m<<",\"signedOrder\":"<<height.size()<<",\"projectiveDirections\":"<<count
        <<",\"depthSum\":"<<std::accumulate(depth.begin(),depth.end(),0LL)<<",\"scaledMass\":"<<base
        <<",\"optimalSpatialCost\":"<<moved<<",\"liftedRadialCost\":"<<radialAbs<<",\"optimalRadialCost\":"<<rankTransport<<"}"<<std::endl;
    }
};
int main(){
 for(auto [n,m]:std::vector<std::pair<int,int>>{{2,2},{3,3},{4,2},{4,4},{6,2},{6,3},{6,6},{8,4},{9,3},{9,9},{10,10},{12,6},{17,17},{25,5},{27,9},{30,30},{35,35},{49,7},{64,8},{81,3},{121,11},{128,2}})CongruenceGroup(n).check(m);
}
