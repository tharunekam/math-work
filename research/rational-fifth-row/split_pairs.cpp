#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using U = unsigned __int128;
using Z = __int128;
using U64 = std::uint64_t;

U read_natural() {
    std::string s;
    std::cin >> s;
    U n=0;
    for (char c : s) n=10*n+(c-'0');
    return n;
}

std::string decimal(U n) {
    if (n<10) return std::string(1, char('0'+n));
    return decimal(n/10)+char('0'+n%10);
}

U64 isqrt(U n) {
    U64 r=static_cast<U64>(std::sqrt(static_cast<long double>(n)));
    while (U(r)*r>n) --r;
    while (U(r+1)*(r+1)<=n) ++r;
    return r;
}

U gcd(U a, U b) {
    while (b) {U rem=a%b; a=b; b=rem;}
    return a;
}

template<unsigned M>
bool square_product_residue(U a, U b) {
    static const auto ok=[] {
        std::array<bool,M> residues{};
        for (unsigned j=0;j<M;++j) residues[j*j % M]=true;
        return residues;
    }();
    return ok[(unsigned(a%M)*unsigned(b%M))%M];
}

void inspect(Z numerator, Z denominator, U e, U h) {
    if (denominator==0 || numerator==0 || (numerator<0)!=(denominator<0)) return;
    U n=numerator<0 ? U(-numerator) : U(numerator);
    U d=denominator<0 ? U(-denominator) : U(denominator);
    if (!square_product_residue<64>(n,d) || !square_product_residue<63>(n,d) ||
        !square_product_residue<65>(n,d) || !square_product_residue<187>(n,d) ||
        !square_product_residue<437>(n,d)) return;
    U g=gcd(n,d); n/=g; d/=g;
    U64 a=isqrt(n);
    if (U(a)*a!=n) return;
    U64 b=isqrt(d);
    if (U(b)*b==d)
        std::cout<<decimal(e)<<' '<<decimal(h)<<' '<<a<<' '<<b<<'\n';
}

struct Part { U e, h, f, g; };
using Choices=std::vector<std::vector<Part>>;

void enumerate(const Choices& choices, unsigned index, Part p, int sign1, int sign2) {
    if (index==choices.size()) {
        const Z f=sign1*Z(p.f), g=sign2*Z(p.g);
        inspect(f-g, Z(p.e)-Z(p.h), p.e, p.h);
        inspect(f+g, Z(p.e)+Z(p.h), p.e, p.h);
        return;
    }
    for (auto w:choices[index])
        enumerate(choices,index+1,{p.e*w.e,p.h*w.h,p.f*w.f,p.g*w.g},sign1,sign2);
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    unsigned tasks;
    if (!(std::cin>>tasks)) return 1;
    for (unsigned t=0;t<tasks;++t) {
        int sign1,sign2;
        unsigned levels;
        std::cin>>sign1>>sign2>>levels;
        Choices choices;
        for (unsigned i=0;i<levels;++i) {
            const U prime=read_natural();
            unsigned a,b;
            std::cin>>a>>b;
            std::vector<U> powers(1,1);
            for (unsigned j=0;j<std::max(a,b);++j) powers.push_back(powers.back()*prime);
            std::vector<Part> part{{1,1,powers[a],powers[b]}};
            for (unsigned j=1;j<=a;++j) part.push_back({powers[j],1,powers[a-j],powers[b]});
            for (unsigned j=1;j<=b;++j) part.push_back({1,powers[j],powers[a],powers[b-j]});
            choices.push_back(part);
        }
        std::cout<<"task "<<t<<'\n';
        enumerate(choices,0,{1,1,1,1},sign1,sign2);
    }
    return std::cin.bad() || !std::cout ? 1:0;
}
