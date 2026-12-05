#include "oracle.hpp"
#include <iostream>
#include <numeric>
#include <random>
#include <set>
int main() {
    std::mt19937 rng(1191);
    for(auto [p,g] : std::vector<std::pair<int,int>>{{5,2},{11,2},{17,3},{31,3},{101,2}}) {
        Integer m=Integer(p)*(p-1);
        for(int iter=0;iter<35;iter++){
            Integer scale=1+rng()%(m-1);while(std::gcd(scale,m)!=1)++scale;
            Ruzsa r(p,g,scale,rng()%m);std::set<Integer> mods;
            for(auto [x,i]:r.residues) for(auto [y,j]:r.residues) if(i<=j) {
                auto [a,b]=r.summands(x+y);
                if(!((i==a&&j==b)||(i==b&&j==a)))return 1;
                if(!mods.insert((x+y)%m).second)return 1;
            }
            for(Integer s=0;s<m;s++)if((r.summands(s).first>=0)!=bool(mods.count(s)))return 1;
            OracleRuler rule(r);std::set<Integer> all;
            std::set<int> used;std::vector<Integer> accepted;
            for(int k=0;k<2500;k++){
                bool modular=rng()%4!=0;
                auto [res,i]=r.residues[rng()%r.residues.size()];
                Integer x=modular?res+(rng()%6)*m:rng()%(6*m);
                bool expected=(!modular||!used.count(i))&&!all.count(2*x);
                for(auto a:accepted)if(all.count(x+a))expected=false;
                bool actual=modular?rule.add_lift(x,i):rule.add_extra(x);
                if(expected!=actual){std::cerr<<"Mismatch "<<p<<" "<<iter<<" "<<k<<"\n";return 1;}
                if(actual){for(auto a:accepted)all.insert(a+x);all.insert(2*x);accepted.push_back(x);if(modular)used.insert(i);}
            }
        }
    }
    std::cout<<"All inverse residues and 437500 mixed insertion decisions matched exhaustive checks.\n";
}
