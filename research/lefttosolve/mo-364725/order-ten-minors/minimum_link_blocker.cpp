// Blocked triangles of a ten-point minimum-degree link. A reported proven
// graph is certified for every missing set within the size and degree caps.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <unordered_set>
#include <vector>
constexpr int MaxD=22;
using Mask=std::uint64_t;
struct Col{unsigned tri,parity;std::array<int,MaxD> coeff{};};
long long det(std::array<std::array<long long,MaxD>,MaxD> a,int n){
    long long prev=1;
    for(int j=0;j<n-1;j++){
        int p=j;while(p<n&&!a[p][j])p++;if(p==n)return 0;
        std::swap(a[p],a[j]);long long v=a[j][j];
        for(int i=j+1;i<n;i++)for(int k=j+1;k<n;k++){
            long long val=a[i][k]*v-a[i][j]*a[j][k];
            if(val%prev)std::abort();
            a[i][k]=val/prev;
        }
        prev=v;
    }
    return std::abs(a[n-1][n-1]);
}
struct Graph {
    int d,cap,node_cap; std::vector<unsigned> E;std::vector<Col> cols;
    std::array<int,9> initial{};int singles=0;
    std::unordered_set<Mask> seen;
    std::uint64_t visits=0,impossible=0,unhit=0,capped=0;
    int maxhits[85][10]{};
    std::vector<unsigned> tris;
    Graph(int size,int maximum,int bound):d(size),cap(maximum),node_cap(bound),E(d){
        for(unsigned t=0;t<512;t++)if(std::popcount(t)==3)tris.push_back(t);
        for(int k=0;k<=9;k++){
            std::vector<int> h;for(unsigned t:tris)h.push_back(std::popcount(t&((1u<<k)-1)));
            std::sort(h.rbegin(),h.rend());
            for(int j=1;j<=84;j++)maxhits[j][k]=maxhits[j-1][k]+h[j-1];
        }
    }
    void prepare(){
        initial.fill(0);cols.clear();singles=0;seen.clear();visits=impossible=unhit=capped=0;
        auto add=[&](unsigned t){for(int i=0;i<9;i++)initial[i]+=(t>>i)&1;};
        for(unsigned e:E)add(e);
        for(unsigned t:tris){
            Col c{t,0,{}};for(int i=0;i<d;i++)if((t&E[i])==E[i]){
                c.parity|=1u<<i;c.coeff[i]=std::popcount(E[i]&((t^E[i])-1))%2?-1:1;
            }
            if(std::popcount(c.parity)==1){++singles;add(t);}
            if(std::popcount(c.parity)>=2)cols.push_back(c);
        }
        if(cols.size()>=63)std::abort();
    }
    bool degree_ok(Mask blocked)const{
        int left=cap-d-singles-std::popcount(blocked);if(left<0)return false;
        auto need=initial;
        for(Mask b=blocked;b;b&=b-1){
            unsigned t=cols[std::countr_zero(b)].tri;
            for(int i=0;i<9;i++)need[i]+=(t>>i)&1;
        }
        for(int&v:need)v=std::max(0,d-v);
        std::sort(need.rbegin(),need.rend());
        int total=0;for(int k=1;k<=9;k++){total+=need[k-1];if(total>maxhits[left][k])return false;}
        return true;
    }
    Mask find_unit(Mask blocked,bool& deficient)const{
        std::vector<int> order;
        for(int j=0;j<(int)cols.size();j++)if(!(blocked>>j&1))order.push_back(j);
        if((int)order.size()<d){deficient=true;return 0;}
        std::mt19937 rng(unsigned(blocked^(blocked>>32))+1729);
        for(int attempt=0;attempt<48;attempt++){
            if(attempt)std::shuffle(order.begin(),order.end(),rng);
            std::array<unsigned,MaxD> piv{};Mask chosen=0;int k=0;
            std::array<std::array<long long,MaxD>,MaxD> a{};
            for(int j:order){
                unsigned x=cols[j].parity;
                while(x){int b=std::countr_zero(x);if(!piv[b]){piv[b]=x;break;}x^=piv[b];}
                if(!x)continue;
                chosen|=Mask(1)<<j;for(int i=0;i<d;i++)a[i][k]=cols[j].coeff[i];
                if(++k==d)break;
            }
            if(k<d){deficient=true;return 0;}
            if(det(a,d)==1)return chosen;
        }
        return 0; // explicitly unresolved; never counts as a positive result
    }
    bool solve(Mask blocked){
        if(!degree_ok(blocked))return true;
        if(!seen.insert(blocked).second)return true;
        if(++visits>std::uint64_t(node_cap)){++capped;return false;}
        bool deficient=false;Mask basis=find_unit(blocked,deficient);
        if(deficient){++impossible;return true;}
        if(!basis){++unhit;return false;}
        for(Mask s=basis;s;s&=s-1)if(!solve(blocked|(s&-s)))return false;
        return true;
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 2;
    Graph g(std::atoi(argv[1]),std::atoi(argv[2]),std::atoi(argv[3]));
    unsigned graphs=0,open=0;std::uint64_t total=0,unhit=0,cap=0;
    while(std::cin>>g.E[0]){
        for(int j=1;j<g.d;j++)if(!(std::cin>>g.E[j]))return 2;
        ++graphs;g.prepare();if(!g.solve(0)){
            open++;std::cout<<"open "<<g.visits<<" "<<g.unhit<<" "<<g.capped;
            for(unsigned e:g.E)std::cout<<' '<<e;
            std::cout<<'\n';
        }
        total+=g.visits;unhit+=g.unhit;cap+=g.capped;
    }
    std::cout<<"graphs "<<graphs<<" open "<<open<<" states "<<total<<" unit_search_unresolved "<<unhit<<" limited "<<cap<<'\n';
}