#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <gmpxx.h>
using Word=unsigned long;

template<unsigned M>
std::array<bool,M> permitted(Word a,Word b,Word c){
    std::array<bool,M> squares{},result{};
    for(unsigned s=0;s<M;++s)squares[s*s%M]=true;
    for(unsigned j=0;j<M;++j){
        auto f=[j](Word s){return (1+(s%M)*j)%M;};
        result[j]=squares[(f(a)*f(b)*f(c))%M];
    }
    return result;
}
int main(int argc,char** argv){
    if(argc!=2)return 2;
    const Word limit=std::stoul(argv[1]);
    Word k,a,b,c,models=0,exact=0,local=0;
    while(std::cin>>k>>a>>b>>c){
        if(!(0<a && a<b && b<c) || limit==0 || c>(~Word(0)-1)/limit)return 2;
        auto r=permitted<64>(a,b,c);auto s=permitted<63>(a,b,c);auto t=permitted<65>(a,b,c);
        auto u=permitted<11>(a,b,c);auto v=permitted<17>(a,b,c);auto w=permitted<19>(a,b,c);
        auto p23=permitted<23>(a,b,c);auto p29=permitted<29>(a,b,c);auto p31=permitted<31>(a,b,c);
        mpz_class value,root;
        for(Word x=1;x<=limit;++x){
            if(!(r[x%64] && s[x%63] && t[x%65] && u[x%11] && v[x%17] && w[x%19] &&
                 p23[x%23] && p29[x%29] && p31[x%31]))continue;
            ++local;value=1+a*x;value*=1+b*x;value*=1+c*x;
            if(mpz_perfect_square_p(value.get_mpz_t())){
                mpz_sqrt(root.get_mpz_t(),value.get_mpz_t());
                std::cout<<k<<' '<<a<<' '<<b<<' '<<c<<' '<<x<<' '<<root<<'\n';++exact;
            }
        }
        ++models;
    }
    std::cerr<<"models "<<models<<" inputs "<<limit<<" local_survivors "<<local<<" exact_squares "<<exact<<'\n';
}
