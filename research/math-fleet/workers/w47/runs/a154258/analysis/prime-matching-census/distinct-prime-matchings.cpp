#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>
struct Shift { int value, ordinary, squared; };
struct Graph {
    std::array<std::vector<int>,64> edges;
    std::array<int,64> matched{},seen{};
    int epoch=0;
    bool extend(int i) {
        for (const int j:edges[i]) {
            if (seen[j]==epoch) continue;
            seen[j]=epoch;
            if (!matched[j] || extend(matched[j])) {matched[j]=i; return true;}
        }
        return false;
    }
    int solve(int nrows) {
        matched.fill(0); seen.fill(0); epoch=0;
        int count=0;
        for(int i=2;i<nrows;++i) {
            ++epoch;
            if (extend(i)) ++count;
        }
        return count;
    }
};
int main(int argc,char** argv) {
    if (argc!=4) return 1;
    const int top=std::stoi(argv[1]);
    if(top<5||top>50000000) return 1;
    std::vector<bool> prime(top+1,true);
    prime[0]=prime[1]=false;
    for(int p=2;p<=top/p;++p) if(prime[p])
        for(int k=p*p;k<=top;k+=p)prime[k]=false;
    std::vector<int> f={0,1};
    while(f.back()<=top)f.push_back(f.back()+f[f.size()-2]);
    std::map<int,std::pair<int,int>> canonical;
    for(int i=2;i<int(f.size());++i) for(int j=2;j<int(f.size());++j) {
        int64_t u=f[i]+int64_t(f[j])*f[j];
        if(u+3>top)break;
        if(f[i]%2||f[j]%2)canonical.emplace(int(u),std::make_pair(i,j));
    }
    std::vector<Shift> shifts;
    for(const auto& e:canonical)shifts.push_back({e.first,e.second.first,e.second.second});
    Graph graph;std::vector<int> census(64),last(64,4);
    std::ofstream values(argv[2],std::ios::binary),history(argv[3]);
    if(!values||!history)return 2;
    history<<"n\tmatching_size\tprime_ordinary_squared\n";
    int maxsize=0;
    for(int n=5;n<=top;++n) {
        for(auto& row:graph.edges)row.clear();
        for(const auto& sh:shifts) {
            int p=n-sh.value;
            if(p<3)break;
            if(prime[p])graph.edges[sh.ordinary].push_back(sh.squared);
        }
        const int count=graph.solve(f.size());++census[count];maxsize=std::max(maxsize,count);
        for(int k=count+1;k<64;++k)last[k]=n;
        values.put(static_cast<char>(count));
        if(n==5 || n==top || (n&(n-1))==0 || n%100003==0) {
            history<<n<<'\t'<<count<<'\t'; bool first=true;
            for(int j=2;j<int(f.size());++j)if(int i=graph.matched[j]) {
                int p=n-f[i]-f[j]*f[j];
                if(!(prime[p] && p>=3 && n==p+f[i]+f[j]*f[j]))throw std::runtime_error("bad witness");
                if(!first)history<<';';
                first=false;history<<p<<','<<i<<','<<j;
            }
            history<<'\n';
        }
    }
    std::cout<<"domain "<<top-4<<" offsets "<<shifts.size()<<" maximum "<<maxsize<<'\n';
    for(int k=0;k<=maxsize;++k)std::cout<<k<<' '<<census[k]<<' '<<last[k]<<'\n';
    return values.good() && history.good()?0:3;
}
