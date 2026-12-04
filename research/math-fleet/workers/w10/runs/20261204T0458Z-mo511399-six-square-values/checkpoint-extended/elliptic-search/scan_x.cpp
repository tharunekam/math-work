#include <gmpxx.h>
#include <iostream>
#include <fstream>
#include <sstream>
#include <vector>
#include <array>
#include <cstdint>
#include <set>
#include <algorithm>
using Z=mpz_class;
struct Sieve{
    unsigned p;std::vector<uint64_t> mask;
    Sieve(unsigned prime,const Z&a,const Z&b,const Z&c):p(prime),mask(p){
        unsigned A=mpz_fdiv_ui(a.get_mpz_t(),p),B=mpz_fdiv_ui(b.get_mpz_t(),p),C=mpz_fdiv_ui(c.get_mpz_t(),p);
        std::vector<bool> qr(p),ok(p);for(unsigned n=0;n<p;n++)qr[n*n%p]=true;
        for(unsigned n=0;n<p;n++)ok[n]=qr[(uint64_t)(A*n+1)*(B*n+1)%p*(C*n+1)%p];
        for(unsigned n=0;n<p;n++){uint64_t bits=0;for(unsigned i=0;i<64;i++)if(ok[(n+i)%p])bits|=uint64_t(1)<<i;mask[n]=bits;}
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 2;std::ifstream in(argv[1]);std::ofstream out(argv[2]);unsigned long lim=std::stoul(argv[3]);std::string line;
    unsigned rows=0,more=0,four=0;uint64_t exact=0;
    while(std::getline(in,line)){
        std::istringstream f(line);Z a,b,c,x;size_t count;f>>a>>b>>c>>count;std::set<Z> known;
        for(size_t i=0;i<count;i++){f>>x;known.insert(x);}
        if(!f||known.size()!=count)throw std::runtime_error("bad control row");
        std::vector<Sieve> sieves;for(auto p:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83})sieves.emplace_back(p,a,b,c);
        std::set<Z> found;
        for(unsigned long base=1;base<=lim;base+=64){
            uint64_t mask=~uint64_t(0);
            for(auto&s:sieves){mask&=s.mask[base%s.p];if(!mask)break;}
            while(mask){
                auto bit=__builtin_ctzll(mask);mask&=mask-1;
                unsigned long u=base+(unsigned)bit;if(u>lim)continue;
                ++exact;Z sq=(a*u+1)*(b*u+1)*(c*u+1);
                if(mpz_perfect_square_p(sq.get_mpz_t()))found.emplace(u);
            }
        }
        for(auto&v:known)if(v<=lim&&!found.count(v))throw std::runtime_error("control witness missing");
        found.insert(known.begin(),known.end());
        if(found.size()>known.size())++more;
        if(found.size()>=4)++four;
        if(found.size()>=3){out<<a<<'\t'<<b<<'\t'<<c<<'\t'<<found.size();for(auto&v:found)out<<'\t'<<v;out<<'\n';}
        ++rows;
    }
    std::cout<<"curves "<<rows<<" inclusive_xlimit "<<lim<<" exact_squares_checked "<<exact<<" curves_with_new "<<more<<" with4plus "<<four<<std::endl;
}
