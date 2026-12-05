#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
#include <gmpxx.h>
using W=std::uint64_t;
class SquareTable {
public:
    unsigned p;
    std::vector<W> words;
    explicit SquareTable(unsigned q):p(q),words(q*q){
        std::vector<bool> good(q);
        for(unsigned t=0;t<q;++t)good[t*t%q]=true;
        for(unsigned a=0;a<q;++a){
            std::vector<unsigned> bits(q);
            for(unsigned b=0;b<q;++b)
                bits[b]=good[W(1+a*a)*(1+a*b)%q*(1+b*b)%q];
            for(unsigned i=0;i<q;++i){
                W mask=0;
                for(unsigned j=0;j<64;++j)if(bits[(i+j)%q])mask|=W(1)<<j;
                words[a*q+i]=mask;
            }
        }
    }
};
int main(int argc,char** argv){
    if(argc!=4)return 2;
    unsigned low=std::stoul(argv[1]),high=std::stoul(argv[2]),bound=std::stoul(argv[3]);
    if(low<1||low>high||high>=bound||bound>1000000000U)return 2;
    const unsigned mods[]={64,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113};
    std::vector<SquareTable> tables;for(unsigned p:mods)tables.emplace_back(p);
    W pairs=0,exact=0,hits=0;
    for(unsigned a=low;a<=high;++a){
        pairs+=bound-a;
        std::array<const W*,std::size(mods)> table;
        for(unsigned k=0;k<tables.size();++k)table[k]=tables[k].words.data()+(a%mods[k])*mods[k];
        for(unsigned base=a+1;base<=bound;base+=64){
            W mask=~W(0);
            for(unsigned k=0;mask&&k<std::size(mods);++k)mask&=table[k][base%mods[k]];
            while(mask){
                unsigned b=base+std::countr_zero(mask);mask&=mask-1;if(b>bound)continue;
                mpz_class z=mpz_class(1+W(a)*a)*(1+W(a)*b)*(1+W(b)*b);
                ++exact;
                if(mpz_perfect_square_p(z.get_mpz_t())){
                    ++hits;mpz_class y;mpz_sqrt(y.get_mpz_t(),z.get_mpz_t());
                    std::cout<<a<<" "<<b<<" "<<y<<"\n";
                }
            }
        }
    }
    std::cerr<<"pairs "<<pairs<<" exact "<<exact<<" hits "<<hits<<"\n";
}
