// Exact integer test of |(mn/k)^r kappa_r/(r-1)!| <= k^2 and of scalar sign.
// Compile with g++ -O3 -std=c++17 high_order_scalar.cpp -lgmpxx -lgmp.
#include "integer_ghost.hpp"
#include <cstdlib>
#include <iomanip>
#include <iostream>

int main(int argc,char**argv) {
    if(argc!=5) return 1;
    int k=atoi(argv[1]),m=atoi(argv[2]),n=atoi(argv[3]),limit=atoi(argv[4]);
    if(k<1 || m<k || n<k || limit<1) return 1;
    Z M=1,N=1;
    for(int i=0;i<k;++i) {
        mpz_lcm_ui(M.get_mpz_t(),M.get_mpz_t(),m-i);
        mpz_lcm_ui(N.get_mpz_t(),N.get_mpz_t(),n-i);
    }
    Row seq=cumulants(k,m,n,limit,M,N);
    mpq_class scale(Z(m)*n,Z(k)*M*N);
    scale.canonicalize();
    Z numer=1,denom=1;
    int worst_r=1, smallest_r=1;
    double worst=0,smallest=1e100;
    for(int r=1;r<=limit;++r) {
        numer*=scale.get_num();
        denom*=scale.get_den();
        Z val=seq[r]*numer;
        if(abs(val)>denom*k*k) {
            std::cout<<"EXACT DISK-BOUND VIOLATION k="<<k<<" m="<<m<<" n="<<n<<" r="<<r
                     <<" numerator="<<val<<" denominator="<<denom<<std::endl;
            return 2;
        }
        if(val<0) {
            std::cout<<"EXACT NEGATIVE SCALAR CUMULANT k="<<k<<" m="<<m<<" n="<<n<<" r="<<r
                     <<" numerator="<<val<<" denominator="<<denom<<std::endl;
        }
        // Comparisons controlling the test above are integer exact; doubles report scale only.
        mpf_class v=mpf_class(val)/mpf_class(denom);
        double a=v.get_d();
        if(a>worst) { worst=a;worst_r=r; }
        if(a<smallest) { smallest=a;smallest_r=r; }
    }
    std::cout<<std::setprecision(9)<<"k="<<k<<" m="<<m<<" n="<<n<<" exact orders=1.."<<limit
             <<" max L~"<<worst<<" at "<<worst_r<<" min L~"<<smallest<<" at "<<smallest_r<<std::endl;
}
