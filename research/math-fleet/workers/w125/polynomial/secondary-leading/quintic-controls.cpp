#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

struct Pair {int a,b;}; // alpha=a/3, beta=b/33
constexpr std::array<Pair,5> coefficients{{{4,-5},{10,-2},{10,2},{20,-1},{20,1}}};
constexpr int modulus=30030;

long positive_mod(long a,long m) {long r=a%m; return r<0?r+m:r;}
long trailing_value(int c,int a) {
    long n=3L*c-a, u=n*(n+3)/2;
    std::vector<int> digits;
    while(true) {
        const int digit=positive_mod(9*u,10);
        digits.push_back(digit);
        const long next=(u-9*digit)/10;
        if(next==u) break;
        u=next;
    }
    long out=0;
    for(int i=(int)digits.size()-2;i>=0;i--) out=10*out+std::abs(digits[i]-digits[i+1]);
    return out;
}
bool true_output(const mpz_class& tri,const std::array<bool,modulus>& square,bool& after_filter) {
    const std::string s=tri.get_str();
    std::string edges;
    edges.reserve(s.size());
    int r=0;
    for(std::size_t i=1;i<s.size();i++){
        const int e=std::abs(s[i]-s[i-1]);
        r=(10*r+e)%modulus;
        edges.push_back(char('0'+e));
    }
    after_filter=square[(8*r+1)%modulus];
    if(!after_filter) return false;
    const mpz_class value=edges.empty()?mpz_class(0):mpz_class(edges,10);
    const mpz_class z=8*value+1;
    return mpz_perfect_square_p(z.get_mpz_t());
}
int main() {
    std::array<bool,modulus> square{};
    for(int i=0;i<modulus;i++) square[(long)i*i%modulus]=true;
    bool pass=false;
    if(!true_output(mpz_class(21),square,pass)) return 1;
    if(true_output(mpz_class(6),square,pass)!=true) return 1; // D of a one-digit number is zero.
    if(true_output(mpz_class(222111),square,pass)) return 1;  // D=100.
    std::uint64_t total=0, near=0, exact=0, families=0;
    for(auto [A,b]:coefficients) {
        std::vector<int> constants;
        for(int c=-1000;c<=1000;c++) {
            const mpz_class z=8*trailing_value(c,A)+1;
            if(mpz_perfect_square_p(z.get_mpz_t())) constants.push_back(c);
        }
        if(constants.size()!=16) return 1;
        families+=constants.size()*65;
        for(int residue=0;residue<22;residue++) {
            mpz_class x; mpz_ui_pow_ui(x.get_mpz_t(),10,110+residue);
            const mpz_class x2=x*x,x3=x2*x,x5=x3*x2;
            const mpz_class numerator=11*A*(x5-1)+b*(x3-x);
            if(numerator%33!=0) return 1;
            const mpz_class base=numerator/33;
            for(int j=-32;j<=32;j++) for(int c:constants) {
                const mpz_class n=base+j*x+c, tri=n*(n+1)/2;
                total++;
                if(true_output(tri,square,pass)) {
                    exact++;
                    std::cout<<"candidate "<<A<<" "<<b<<" "<<j<<" "<<c<<" "<<residue<<"\n";
                }
                near+=pass;
            }
        }
    }
    std::cout<<"families "<<families<<" samples "<<total<<" modular "<<near<<" exact "<<exact<<"\n";
    return 0;
}
