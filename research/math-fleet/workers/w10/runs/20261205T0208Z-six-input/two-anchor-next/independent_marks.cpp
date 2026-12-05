// Read primitive triples of arbitrary size; independent GMP checks of all 1000000 inputs.
#include <gmpxx.h>
#include <array>
#include <iostream>
#include <vector>
int main() {
    mpz_class a,b,c;
    const std::array<unsigned,10> mods={256,63,65,11,17,19,23,29,31,37};
    while(std::cin>>a>>b>>c) {
        std::array<std::vector<bool>,10> good;
        for(size_t i=0;i<mods.size();++i) {
            unsigned m=mods[i];std::vector<bool> sq(m);
            for(unsigned r=0;r<m;++r)sq[r*r%m]=true;
            unsigned ar=mpz_fdiv_ui(a.get_mpz_t(),m),br=mpz_fdiv_ui(b.get_mpz_t(),m),cr=mpz_fdiv_ui(c.get_mpz_t(),m);
            for(unsigned r=0;r<m;++r)good[i].push_back(sq[((1+ar*r)%m)*((1+br*r)%m)*((1+cr*r)%m)%m]);
        }
        std::cout<<a<<" "<<b<<" "<<c;
        for(unsigned x=1;x<=1000000;++x) {
            bool keep=true;
            for(size_t i=0;i<mods.size();++i)if(!good[i][x%mods[i]]){keep=false;break;}
            if(!keep) continue;
            mpz_class f=(1+a*x)*(1+b*x)*(1+c*x);
            if(mpz_perfect_square_p(f.get_mpz_t()))std::cout<<" "<<x;
        }
        std::cout<<"\n";
    }
}
