#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <gmpxx.h>
using U=std::uint64_t;
using Z=mpz_class;
int main(int argc,char**argv){
    if(argc!=2)return 2;
    U bound=std::stoull(argv[1]);if(!bound||bound>100000000000000000ULL)return 2;
    constexpr unsigned wheel=1155;
    constexpr unsigned primes[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89};
    unsigned d;Z b,c;
    while(std::cin>>d>>b>>c){
        if(d!=1&&d!=13)return 2;
        auto height=[d](U j){return U(d)*j*(j+1)+(d-1)/4;};
        U hi=1;while(height(hi)<=bound)hi*=2;
        U lo=0;while(hi-lo>1){U mid=(lo+hi)/2;if(height(mid)<=bound)lo=mid;else hi=mid;}
        std::vector<std::vector<bool>> ok;
        for(unsigned p:primes){
            unsigned bp=mpz_fdiv_ui(b.get_mpz_t(),p),cp=mpz_fdiv_ui(c.get_mpz_t(),p);
            std::vector<bool> qr(p),a(p);
            for(unsigned k=0;k<p;++k)qr[k*k%p]=true;
            for(unsigned j=0;j<p;++j){
                U x=height(j)%p;
                a[j]=qr[(d*(1+bp*x)%p)*(1+cp*x)%p];
            }
            ok.push_back(a);
        }
        U tests=0;std::vector<U> hits;
        for(unsigned st=0;st<wheel;++st){
            if(!ok[0][st%3]||!ok[1][st%5]||!ok[2][st%7]||!ok[3][st%11])continue;
            for(U j=st;j<=lo;j+=wheel){
                if(!j&&d==1)continue;
                bool pass=true;for(unsigned i=4;i<ok.size();++i)if(!ok[i][j%primes[i]]){pass=false;break;}
                if(!pass)continue;
                U x=height(j);Z f=d*(1+b*x)*(1+c*x);++tests;
                if(mpz_perfect_square_p(f.get_mpz_t()))hits.push_back(x);
            }
        }
        std::cout<<d<<" "<<b<<" "<<lo<<" "<<tests;
        for(U x:hits)std::cout<<" "<<x;std::cout<<"\n";std::cout.flush();
    }
}