#include <algorithm>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <vector>

using U = unsigned;
using Z = mpz_class;

unsigned long scale(unsigned long a) {
    unsigned long b=10;
    while (b<=a) b*=10;
    return b;
}
bool candidate_exponent(unsigned f, const Z& c, unsigned qmin, unsigned e) {
    Z v;
    mpz_ui_pow_ui(v.get_mpz_t(),qmin,e-1);
    return f*v<=(100*c+11)*e;
}
bool above(unsigned f,const Z& q,unsigned e,unsigned long b,const Z& target) {
    Z v;
    mpz_pow_ui(v.get_mpz_t(),q.get_mpz_t(),e);
    return f*v>=b*q+target;
}
int main(int argc,char**argv) {
    if(argc!=2) return 2;
    U lim=std::stoul(argv[1]);
    if(lim>100000000) return 2;
    std::vector<std::uint16_t> spf(lim / 2 + 1);
    for (U p=3; std::uint64_t(p)*p<=lim; p+=2) {
        if (spf[p/2]) continue;
        for (U j=p*p; j<=lim; j+=2*p)
            if (!spf[j/2]) spf[j/2]=p;
    }
    std::uint64_t exp_pairs=0,length_cells=0,integral=0,probable=0;
    for(U f=1;f<=lim;++f){
        Z c=0;
        U largest=1;
        for(U v=f;v>1;){
            U p=(v%2==0 ? 2 : (spf[v/2] ? spf[v/2] : v)),e=0;
            do{v/=p;++e;}while(v%p==0);
            largest=p;
            c=c*scale(p)+p;
            c=c*scale(e)+e;
        }
        U qmin=largest+1;
        for(U e=2;candidate_exponent(f,c,qmin,e);++e){
            if ((f%2==0&&e%2!=0)||(f%5==0&&e%5!=0)) continue;
            ++exp_pairs;
            Z bound=(100*c+11)*e/f,qmax;
            mpz_root(qmax.get_mpz_t(),bound.get_mpz_t(),e-1);
            unsigned long b=scale(e);
            for(Z lo10=1;lo10<=qmax;lo10*=10){
                Z hi10=10*lo10-1, lo=std::max(lo10,Z(qmin)), hi=std::min(hi10,qmax);
                if(lo>hi)continue;
                Z target=c*b*(hi10+1)+e;
                if(!above(f,hi,e,b,target))continue;
                ++length_cells;
                while(lo<hi){
                    Z mid=(lo+hi)/2;
                    if(above(f,mid,e,b,target))hi=mid;else lo=mid+1;
                }
                Z v;
                mpz_pow_ui(v.get_mpz_t(),lo.get_mpz_t(),e);
                if(f*v!=b*lo+target)continue;
                ++integral;
                std::cout<<"INTEGER F="<<f<<" C="<<c<<" e="<<e<<" q="<<lo<<" n="<<f*v<<"\n"<<std::flush;
                if(mpz_probab_prime_p(lo.get_mpz_t(),35)==0)continue;
                ++probable;
                std::cout<<"CANDIDATE F="<<f<<" C="<<c<<" e="<<e<<" q="<<lo<<" n="<<f*v<<"\n"<<std::flush;
            }
        }
    }
    std::cout<<"max_prefix="<<lim<<" tested_exponent_pairs="<<exp_pairs<<" upper_bracket_cells="<<length_cells
             <<" integer_roots="<<integral<<" probable_primes="<<probable<<"\n";
}
