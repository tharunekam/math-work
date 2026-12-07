#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
constexpr unsigned top = 2097153;

void check(bool condition, const char* why) {
    if (!condition) throw std::runtime_error(why);
}
mpz_class read_raw(const std::string& filename) {
    FILE* input = std::fopen(filename.c_str(),"rb");
    if (!input) throw std::runtime_error("missing "+filename);
    mpz_class result;
    check(mpz_inp_raw(result.get_mpz_t(),input)>0 && std::fgetc(input)==EOF,"invalid GMP magnitude");
    std::fclose(input);
    return result;
}
mpz_class multiply(std::vector<mpz_class> values) {
    while (values.size()>1) {
        std::vector<mpz_class> next;
        next.reserve((values.size()+1)/2);
        for (std::size_t i=0;i<values.size();i+=2) {
            if (i+1<values.size()) values[i] *= values[i+1];
            next.emplace_back(std::move(values[i]));
        }
        values=std::move(next);
    }
    return values.empty()?mpz_class(1):std::move(values[0]);
}
int main(int argc,char** argv) {
    if (argc!=3) return 2;
    std::vector<bool> composite(top+1,false);
    for (unsigned p=2;p*p<=top;++p) if (!composite[p])
        for (unsigned x=p*p;x<=top;x+=p) composite[x]=true;
    std::vector<mpz_class> powers;
    std::vector<unsigned> roots;
    for (unsigned p=2;p<=top;++p) if (!composite[p]) {
        if (p>=1732051 && p<=2000000) roots.push_back(p);
        unsigned exponent=0;
        for (unsigned q=top/p;q;q/=p) exponent+=q;
        mpz_class term;
        mpz_ui_pow_ui(term.get_mpz_t(),p,exponent);
        powers.emplace_back(std::move(term));
    }
    const auto small_primes=powers.size();
    mpz_class factorial=multiply(std::move(powers));
    std::string base=argv[2];
    check(factorial==read_raw(base+"/factorial.mpz"),"factorial factorization mismatch");
    std::ifstream input(argv[1]);
    check(input.good(),"missing menus");
    std::vector<mpz_class> partial;
    U count=0,lo=UINT64_MAX,hi=0;
    for (std::string line;std::getline(input,line);) {
        std::istringstream row(line);
        U m;row>>m;
        check(partial.size()<roots.size() && m==roots[partial.size()],"unexpected prime root");
        std::vector<mpz_class> group;
        U last=0;
        for (U d;row>>d;) {
            check(d>last && d<m*m,"unsorted or out-of-range displacement");
            last=d;
            U p=m*m-d;
            check((p&1) && top<p && p<U(top)*top,"candidate outside certified prime range");
            lo=std::min(lo,p);hi=std::max(hi,p);
            group.emplace_back(p);++count;
        }
        check(row.eof() && !group.empty(),"invalid menu");
        partial.emplace_back(multiply(std::move(group)));
    }
    check(partial.size()==roots.size() && count==1010891,"incomplete list");
    mpz_class product=multiply(std::move(partial)), inverse=read_raw(base+"/factorial-inverse.mpz");
    check(product==read_raw(base+"/menu-product.mpz"),"initial and independent product mismatch");
    check(inverse>0 && inverse<product,"invalid inverse");
    mpz_class difference=factorial*inverse-1, quotient;
    check(mpz_divisible_p(difference.get_mpz_t(),product.get_mpz_t()),"inverse fails");
    mpz_divexact(quotient.get_mpz_t(),difference.get_mpz_t(),product.get_mpz_t());
    check(quotient*product+1==factorial*inverse,"integer identity fails");
    std::cout<<"roots "<<roots.size()<<" candidates "<<count<<" min "<<lo<<" max "<<hi
             <<" factorial_prime_powers "<<small_primes<<" quotient_bits "<<mpz_sizeinbase(quotient.get_mpz_t(),2)
             <<" exact_difference 1\n";
}
