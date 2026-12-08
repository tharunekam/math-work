#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

struct Check {
    std::vector<int> big;
    std::vector<std::pair<int,int>> pairs;
    std::array<std::array<bool,12>,12> in_shadow{};
    std::array<int,13> label{};
    std::vector<int> options,order;
    std::array<int,13> taking{};
    unsigned long long tested=0;
    bool color(int j) {
        if (j==int(big.size())) return true;
        int b=order[j];
        for (int c=1;c<13;c++) {
            if (!(options[b]&(1<<c)) || (taking[c]&big[b])) continue;
            taking[c]^=big[b];
            if (color(j+1)) return true;
            taking[c]^=big[b];
        }
        return false;
    }
    bool test() {
        ++tested;
        taking.fill(0);
        for (auto [a,b]:pairs) {
            int c=(label[a]+label[b])%13;
            if (!c) return false;
            taking[c] |= (1<<a)|(1<<b);
        }
        for (size_t j=0;j<big.size();j++) {
            options[j]=0;
            for (int c=1;c<=12;c++) if (!(taking[c]&big[j])) options[j]|=1<<c;
            if (!options[j]) return false;
        }
        std::iota(order.begin(),order.end(),0);
        std::sort(order.begin(),order.end(),[&](int i,int j){
            int a=std::popcount((unsigned)options[i]),b=std::popcount((unsigned)options[j]);
            return a!=b?a<b:i<j;
        });
        return color(0);
    }
    bool place(int residue,int open) {
        if (residue==7) return test();
        for(int a=0;a<12;a++) if(open>>a&1)
            for(int b=0;b<12;b++) if(a!=b && (open>>b&1) && in_shadow[a][b]){
                label[a]=residue;label[b]=13-residue;
                if(place(residue+1,open^(1<<a)^(1<<b))) return true;
            }
        return false;
    }
    bool run(std::string input) {
        std::replace(input.begin(),input.end(),',',' ');
        std::istringstream src(input);
        for(int m;src>>m;) big.push_back(m);
        options.resize(big.size());order.resize(big.size());
        for (int i=0;i<13;i++)for(int j=i+1;j<13;j++){
            int mask=(1<<i)|(1<<j);
            if(std::any_of(big.begin(),big.end(),[=](int m){return (mask&m)==mask;}))
                in_shadow[i][j]=in_shadow[j][i]=true;
            else pairs.emplace_back(i,j);
        }
        label[12]=0;label[0]=1;
        for(int j=1;j<12;j++)if(in_shadow[0][j]){
            label[j]=12;
            if(place(2,4095^1^(1<<j)))return true;
        }
        return false;
    }
};
int main(){
    std::string line;
    for(int index=0;std::getline(std::cin,line);index++){
        Check c;bool exists=c.run(line);
        std::cout<<index<<' '<<exists<<' '<<c.tested<<std::endl;
    }
}
