#include <gmpxx.h>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

// Generate rigorous safe-prime cover rows after a previously checked endpoint.
static unsigned modpow(unsigned a, unsigned b, unsigned p) {
    unsigned long long r=1, x=a;
    for (; b; b>>=1, x=x*x%p) if (b&1) r=r*x%p;
    return static_cast<unsigned>(r);
}
static bool minus_one(const mpz_class &b, const mpz_class &e, const mpz_class &n) {
    mpz_class v;
    mpz_powm(v.get_mpz_t(), b.get_mpz_t(), e.get_mpz_t(), n.get_mpz_t());
    return v==n-1;
}
int main(int argc, char **argv) {
    std::cout.exceptions(std::ios::badbit | std::ios::failbit);
    if (argc!=3) { std::cerr<<"usage: generate LAST_COVERED STOP_BINARY_EXPONENT\n"; return 2; }
    mpz_class n=mpz_class(argv[1])+1, target=mpz_class(1)<<std::stoul(argv[2]);
    if(n<1000000000) throw std::runtime_error("extension needs large initial endpoint");
    constexpr unsigned block=131072, bound=32000;
    std::vector<bool> composite(bound+1);
    std::vector<unsigned> primes;
    for(unsigned p=2; p<=bound; ++p) if(!composite[p]) {
        if(p>2) primes.push_back(p);
        for(unsigned k=p+p;k<=bound;k+=p) composite[k]=true;
    }
    while(n<=target) {
        // Search near the upper endpoint to obtain roughly 1.49 times the last coverage.
        mpz_class limit=3*n, start=149*n/50;
        const auto exponent=(mpz_sizeinbase(limit.get_mpz_t(),2)+1)/2;
        mpz_class step=mpz_class(1)<<exponent, q0=(start/step)*step+1;
        bool found=false;
        while(!found) {
            if(q0>=limit) throw std::runtime_error("no suitable pair in this interval");
            std::vector<unsigned char> removed(block);
            for(unsigned p:primes) {
                unsigned inv=modpow(modpow(2,exponent,p),p-2,p);
                unsigned qr=mpz_fdiv_ui(q0.get_mpz_t(),p);
                unsigned i1=static_cast<unsigned>((uint64_t(p-qr)*inv)%p);
                unsigned i2=static_cast<unsigned>((uint64_t(p-(2*qr+1)%p)*inv*((p+1)/2))%p);
                for(unsigned i=i1;i<block;i+=p) removed[i]=1;
                for(unsigned i=i2;i<block;i+=p) removed[i]=1;
            }
            for(unsigned i=0;i<block&&!found;++i) if(!removed[i]) {
                mpz_class q=q0+i*step, p=2*q+1;
                if(p>=6*n-6) throw std::runtime_error("interval end");
                mpz_class base=2;
                while(mpz_jacobi(base.get_mpz_t(),q.get_mpz_t())!=-1 && base<300) ++base;
                if(base==300 || !minus_one(base,(q-1)/2,q) || !minus_one(2,q,p)) continue;
                if(p<4*n-1 || p%3==0 || step*step<=q) throw std::runtime_error("invalid row");
                std::cout<<"{\"p\":\""<<p<<"\",\"e\":"<<exponent<<",\"base\":\""<<base<<"\"}"<<std::endl;
                n=(p+1)/4+1; found=true;
            }
            q0+=block*step;
        }
    }
}
