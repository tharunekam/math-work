#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Integer = mpz_class;

Integer ten_power(unsigned k) {
    Integer x;
    mpz_ui_pow_ui(x.get_mpz_t(), 10, k);
    return x;
}

Integer tail_difference(long p) {
    Integer w = Integer(p)*(p+3)/2, result=0, place=1;
    int previous=-1;
    while (true) {
        int digit = (10-static_cast<int>(mpz_fdiv_ui(w.get_mpz_t(),10)))%10;
        if (previous>=0) {
            result += place*std::abs(digit-previous);
            place *= 10;
        }
        Integer next = (w-9*digit)/10;
        if (next==w) return result;
        previous=digit;
        w=next;
    }
}

bool is_triangular(const Integer& y) {
    Integer discriminant=8*y+1;
    return mpz_perfect_square_p(discriminant.get_mpz_t())!=0;
}

int main() {
    constexpr int constant_bound=30000, linear_bound=2000;
    const std::array<std::pair<int,int>,5> shapes={{{4,-5},{10,-2},{10,2},{20,-1},{20,1}}};
    std::vector<int> constants;
    for (int p=-constant_bound; p<=constant_bound; ++p)
        if (is_triangular(tail_difference(p))) constants.push_back(p);

    constexpr unsigned modulus=30030;
    std::array<bool,modulus> squares{};
    for (unsigned v=0; v<modulus; ++v) squares[(v*v)%modulus]=true;
    long total=0, modular_pass=0, exact_hits=0;
    for (unsigned k=88; k<110; ++k) {
        Integer x=ten_power(k), x2=x*x, x4=x2*x2;
        long on_class=0;
        for (auto [a,b] : shapes) {
            Integer base=11*a*x4+b*x2;
            for (int g=-linear_bound; g<=linear_bound; ++g) {
                if (g==0 || (b+((k%2)?-g:g))%11) continue;
                Integer linear=base+g*x;
                for (const int p : constants) {
                    if ((11*(a+p)+b+g)%3) continue;
                    Integer numerator=linear+11*p;
                    if (!mpz_divisible_ui_p(numerator.get_mpz_t(),33)) return 2;
                    Integer n=numerator/33, m=n*(n+1)/2;
                    std::string digits=m.get_str();
                    unsigned residue=0;
                    for (size_t i=1; i<digits.size(); ++i)
                        residue=(10*residue+static_cast<unsigned>(std::abs(digits[i]-digits[i-1])))%modulus;
                    ++total; ++on_class;
                    if (!squares[(8*residue+1)%modulus]) continue;
                    ++modular_pass;
                    std::string edges;
                    edges.reserve(digits.size()-1);
                    for (size_t i=1; i<digits.size(); ++i)
                        edges.push_back(static_cast<char>('0'+std::abs(digits[i]-digits[i-1])));
                    if (is_triangular(Integer(edges,10))) {
                        ++exact_hits;
                        std::cout<<"hit "<<a<<" "<<b<<" "<<g<<" "<<p<<" "<<k<<"\n";
                    }
                }
            }
        }
        std::cout<<"class "<<k<<" "<<on_class<<"\n"<<std::flush;
    }
    std::cout<<"constants "<<constants.size()<<" evaluated "<<total<<" modular_candidates "
        <<modular_pass<<" exact "<<exact_hits<<"\n";
}
