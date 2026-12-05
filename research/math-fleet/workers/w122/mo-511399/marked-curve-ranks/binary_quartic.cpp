#include <algorithm>
#include <array>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <vector>
using Z=mpz_class;
constexpr int ps[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47};
int main(int argc,char**argv){
    if(argc!=3)return 2;int S=std::atoi(argv[1]),Q=std::atoi(argv[2]),tag;std::array<Z,5> A;
    while(std::cin>>tag>>A[0]>>A[1]>>A[2]>>A[3]>>A[4]){
        std::array<std::vector<char>,14> allow;
        for(int j=0;j<14;++j){
            int l=ps[j];std::vector<char> sq(l);for(int t=0;t<l;++t)sq[t*t%l]=1;
            std::array<int,5> c;for(int k=0;k<5;++k)c[k]=mpz_fdiv_ui(A[k].get_mpz_t(),l);
            allow[j].resize(l*l);
            for(int q=0;q<l;++q)for(int s=0;s<l;++s){
                int val=c[0],den=1;for(int k=1;k<5;++k){den=den*q%l;val=(val*s+c[k]*den)%l;}
                allow[j][q*l+s]=sq[val];
            }
        }
        bool got=false;
        for(int q=1;q<=Q && !got;++q){
            std::array<int,14> off;for(int j=0;j<14;++j)off[j]=(q%ps[j])*ps[j];
            for(int s=-S;s<=S;++s){
                bool ok=true;for(int j=0;j<14;++j){int h=s%ps[j];if(h<0)h+=ps[j];if(!allow[j][off[j]+h]){ok=false;break;}}
                if(!ok || std::gcd(std::abs(s),q)!=1)continue;
                Z f=A[0],t=1;for(int j=1;j<=4;++j){t*=q;f=f*s+A[j]*t;}
                if(f<=0 || !mpz_perfect_square_p(f.get_mpz_t()))continue;
                std::cout<<"["<<tag<<","<<s<<","<<q<<",\""<<sqrt(f)<<"\"]\n";std::cout.flush();got=true;break;
            }
        }
    }
}
