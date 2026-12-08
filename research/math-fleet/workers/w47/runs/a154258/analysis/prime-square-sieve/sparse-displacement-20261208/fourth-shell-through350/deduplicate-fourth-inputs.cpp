#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <tuple>
#include <vector>
int main(int argc,char**argv){
    if(argc!=3)return 1;
    mpz_class m(argv[1]);std::vector<mpz_class> f{0,1};
    while(f.back()<=2*m)f.push_back(f.back()+f[f.size()-2]);
    std::vector<mpz_class> sq;for(const auto& n:f)sq.push_back(n*n);
    using Row=std::tuple<uint64_t,uint16_t,uint16_t>;std::vector<Row> all;all.reserve(910000);
    for(uint16_t i=2;i<f.size();++i)for(uint16_t j=2;j<f.size();++j){
        mpz_class u=f[i]+sq[j];if(u>2*m)break;
        if(mpz_even_p(f[i].get_mpz_t())&&mpz_even_p(f[j].get_mpz_t()))continue;
        uint64_t key=0;size_t count=0;mpz_fdiv_r_2exp(u.get_mpz_t(),u.get_mpz_t(),64);
        mpz_export(&key,&count,-1,sizeof(key),0,0,u.get_mpz_t());all.emplace_back(key,i,j);
    }
    std::sort(all.begin(),all.end());std::ofstream out(argv[2]);
    std::vector<mpz_class> known;uint64_t prev=0;size_t total=0;
    for(auto [key,i,j]:all){
        if(key!=prev){known.clear();prev=key;}
        mpz_class u=f[i]+sq[j];
        if(std::find(known.begin(),known.end(),u)!=known.end())continue;
        known.push_back(u);out<<i<<' '<<j<<'\n';++total;
    }
    std::cout<<all.size()<<" representations "<<total<<" distinct offsets"<<std::endl;
    return out.good()&&all.size()==902973&&total==902023?0:2;
}
