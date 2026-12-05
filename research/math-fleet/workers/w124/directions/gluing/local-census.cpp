#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using Mask=std::uint64_t;
struct Local {
    std::array<std::vector<int>,60> rows;
    std::array<std::array<int,12>,12> column{};
    std::array<std::array<std::array<int,6>,6>,6> direction{};
    std::vector<Mask> footprint;
    std::vector<int> triple;
    std::array<int,20> counts{};
    std::map<std::array<int,20>,std::uint64_t> profiles;
    std::uint64_t nodes=0;
    Local(){
        int c=0;
        for(int i=0;i<12;++i)for(int j=i+1;j<12;++j)if(i/2!=j/2)column[i][j]=c++;
        assert(c==60);
        int t=0;
        for(int i=0;i<6;++i)for(int j=i+1;j<6;++j)for(int k=j+1;k<6;++k)direction[i][j][k]=t++;
        for(int i=0;i<12;++i)for(int j=i+1;j<12;++j)for(int k=j+1;k<12;++k){
            if(i/2==j/2||j/2==k/2)continue;
            int col[]={column[i][j],column[i][k],column[j][k]};
            Mask mask=0;int id=footprint.size();
            for(int n:col){rows[n].push_back(id);mask|=Mask(1)<<n;}
            footprint.push_back(mask);triple.push_back(direction[i/2][j/2][k/2]);
        }
        assert(footprint.size()==160);
        for(auto &r:rows)assert(r.size()==8);
    }
    void solve(Mask uncovered){
        ++nodes;
        if(!uncovered){++profiles[counts];return;}
        int fewest=9;std::array<int,8> best{};
        for(Mask m=uncovered;m;m&=m-1){
            int c=std::countr_zero(m),n=0;std::array<int,8> choices{};
            for(int row:rows[c])if((footprint[row]&uncovered)==footprint[row])choices[n++]=row;
            if(!n)return;
            if(n<fewest){fewest=n;best=choices;}
        }
        for(int i=0;i<fewest;++i){
            int row=best[i],k=triple[row];
            ++counts[k];solve(uncovered^footprint[row]);--counts[k];
        }
    }
};
int main(){
    Local s;s.solve((Mask(1)<<60)-1);
    std::cout<<"{\"nodes\":"<<s.nodes<<",\"profiles\":[";
    bool first=true;
    for(auto &[w,n]:s.profiles){
        if(!first)std::cout<<',';
        first=false;
        std::cout<<"{\"multiplicities\":[";
        for(int i=0;i<20;++i)std::cout<<(i?",":"")<<w[i];
        std::cout<<"],\"labelled_systems\":"<<n<<"}";
    }
    std::cout<<"]}\n";
}
