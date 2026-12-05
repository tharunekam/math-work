// Exact rational leading-difference screen for 1 <= a/q < 10.
#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <vector>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>

struct Result {
    bool square;
    mpq_class value;
};

static const mpz_class& ten_power(unsigned n) {
    static std::map<unsigned,mpz_class> cache;
    auto item = cache.try_emplace(n);
    if (item.second) mpz_ui_pow_ui(item.first->second.get_mpz_t(),10,n);
    return item.first->second;
}

static unsigned period(unsigned d) {
    static std::map<unsigned,unsigned> cache;
    auto it=cache.find(d);
    if (it!=cache.end()) return it->second;
    unsigned n=1, r=10%d;
    while (r!=1) { r=(10*r)%d; ++n; }
    return cache[d]=n;
}

static Result test(unsigned a, unsigned q, int witness, const std::vector<unsigned>& primes) {
    unsigned num=a*a, den=2*q*q, scale_num=1, scale_den=1;
    if (num<den) { num*=10; scale_den=10; }
    else if (num>=10*den) { den*=10; scale_num=10; }
    unsigned g=std::gcd(num,den);
    num/=g; den/=g;
    unsigned d=den, mu2=0, mu5=0;
    while (d%2==0) { d/=2; ++mu2; }
    while (d%5==0) { d/=5; ++mu5; }
    if (d==1) throw std::runtime_error("terminating input");
    // After max(v2,v5) digits the input tail repeats.
    // One more difference bridges its boundary and leaves an entirely periodic remainder.
    unsigned pre=std::max(mu2,mu5)+1, len=period(d);
    unsigned rem=num%den, last=num/den;
    auto read_difference=[&]() {
        unsigned next=(10*rem)/den;
        rem=(10*rem)%den;
        int result=std::abs(int(last)-int(next));
        last=next;
        return char('0'+result);
    };
    mpz_class prefix=0;
    for (unsigned i=0;i<pre;++i) prefix=10*prefix+unsigned(read_difference()-'0');
    unsigned saved_rem=rem, saved_last=last;
    std::string digits; digits.reserve(len);
    for (unsigned i=0;i<len;++i) digits.push_back(read_difference());
    if (rem!=saved_rem || last!=saved_last) throw std::runtime_error("period check failed");
    mpz_class cycle(digits,10);
    mpz_class repunit=ten_power(len)-1;
    mpz_class top=8*scale_num*(prefix*repunit+cycle);
    mpz_class bottom=scale_den*ten_power(pre)*repunit;
    if (witness>=0) {
        if (witness==0) {
            if (top!=0) throw std::runtime_error("zero witness with positive transform");
        } else {
            if (static_cast<size_t>(witness)>primes.size()) throw std::runtime_error("bad witness index");
            unsigned p=primes[witness-1];
            unsigned v=mpz_fdiv_ui(top.get_mpz_t(),p)*mpz_fdiv_ui(bottom.get_mpz_t(),p)%p;
            if (mpz_kronecker_ui(mpz_class(v).get_mpz_t(),p)!=-1)
                throw std::runtime_error("invalid nonsquare witness");
        }
    }
    // top / bottom is a rational square exactly when top*bottom is an integer square.
    // A small Legendre obstruction avoids large unnecessary products.
    for (unsigned p : {1009u,1013u,1019u,1021u,1031u,1033u,1039u,1049u,1051u,1061u}) {
        unsigned x=mpz_fdiv_ui(top.get_mpz_t(),p)*mpz_fdiv_ui(bottom.get_mpz_t(),p)%p;
        if (mpz_kronecker_ui(mpz_class(x).get_mpz_t(),p)<0) return {false,0};
    }
    mpz_class product=top*bottom;
    if (!mpz_perfect_square_p(product.get_mpz_t())) return {false,0};
    mpq_class value(top,8*bottom); value.canonicalize();
    return {true,value};
}
int main(int argc,char**argv) {
    unsigned limit=argc>1?std::stoul(argv[1]):200;
    if (limit>1000) throw std::runtime_error("32-bit bound");
    std::ifstream certificate;
    if(argc>2) { certificate.open(argv[2],std::ios::binary); if(!certificate) return 2; }
    std::vector<unsigned> primes;
    for(unsigned p=1009;primes.size()<127;++p) {
        bool prime=true;
        for(unsigned i=2;i*i<=p;++i) if(p%i==0) {prime=false;break;}
        if(prime) primes.push_back(p);
    }
    for (unsigned q=1;q<=limit;++q) {
        unsigned d=q;
        while (d%2==0) d/=2;
        while (d%5==0) d/=5;
        if (d==1) continue;
        unsigned count=0,hits=0;
        for (unsigned a=q;a<10*q;++a) {
            if (std::gcd(a,q)!=1) continue;
            int witness=-1;
            if(argc>2) {
                witness=certificate.get();
                if(witness<0) throw std::runtime_error("truncated witness file");
            }
            auto r=test(a,q,witness,primes); ++count;
            if (r.square) {
                ++hits;
                std::cerr << "hit " << a << "/" << q << " K=" << r.value << "\n";
            }
        }
        std::cout << q << ',' << count << ',' << hits << '\n' << std::flush;
    }
    if(argc>2 && certificate.get()!=EOF) throw std::runtime_error("trailing witnesses");
}
