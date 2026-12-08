// Arbitrary-precision signed four-cycle search, using GMP. Enumerate each
// coprime divisor pair once by a Cartesian product of two balanced half lists.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <memory>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>

using U = std::uint32_t;
using V = std::uint64_t;
using Z = mpz_class;
constexpr std::array<U, 5> moduli = {256, 45045, 7429, 33263, 82861};
using Residues = std::array<std::array<U, 4>, moduli.size()>;
struct Factor { unsigned long p; int a,b; };
struct Entry {
    Z m,n,l,h;
    Residues residues;
};
std::array<std::vector<bool>, moduli.size()> squares;
struct Half {
    std::vector<Factor> primes;
    std::vector<Entry> entries;
    V cost=1;
    void generate(std::size_t k, const Z &m, const Z &n, const Z &l, const Z &h) {
        if (k==primes.size()) {
            Entry e{m,n,l,h,{}};
            for (std::size_t s=0;s<moduli.size();++s) {
                auto v=moduli[s];
                e.residues[s]={U(mpz_fdiv_ui(m.get_mpz_t(),v)),U(mpz_fdiv_ui(n.get_mpz_t(),v)),
                               U(mpz_fdiv_ui(l.get_mpz_t(),v)),U(mpz_fdiv_ui(h.get_mpz_t(),v))};
            }
            entries.push_back(std::move(e));
            return;
        }
        auto [p,a,b]=primes[k];
        generate(k+1,m,n,l,h);
        Z mm=m,ll=l;
        for (int i=0;i<a;++i) { mm*=p; mpz_divexact_ui(ll.get_mpz_t(),ll.get_mpz_t(),p); generate(k+1,mm,n,ll,h); }
        Z nn=n,hh=h;
        for (int i=0;i<b;++i) { nn*=p; mpz_divexact_ui(hh.get_mpz_t(),hh.get_mpz_t(),p); generate(k+1,m,nn,l,hh); }
    }
    void build(int lsign,int hsign) {
        Z l=lsign,h=hsign;
        for(auto f:primes) {
            for(int i=0;i<f.a;++i)l*=f.p;
            for(int i=0;i<f.b;++i)h*=f.p;
        }
        entries.reserve(cost);
        generate(0,Z(1),Z(1),l,h);
        if(entries.size()!=cost)throw std::logic_error("incomplete half");
    }
};
template<std::size_t S>
unsigned filter(const Entry &x,const Entry &y,unsigned active) {
    constexpr U q=moduli[S];
    auto &a=x.residues[S];auto &b=y.residues[S];
    const U m=V(a[0])*b[0]%q,n=V(a[1])*b[1]%q,l=V(a[2])*b[2]%q,h=V(a[3])*b[3]%q;
    if ((active&1) && !squares[S][V(h+l)*(m+q-n)%q]) active &= ~1U;
    if ((active&2) && !squares[S][V(l+q-h)*(m+n)%q]) active &= ~2U;
    if constexpr (S+1<moduli.size()) {
        if(active) return filter<S+1>(x,y,active);
    }
    return active;
}
int main() {
    for(std::size_t s=0;s<moduli.size();++s) {
        U q=moduli[s];squares[s].resize(q);
        for(U i=0;i<q;++i)squares[s][V(i)*i%q]=true;
    }
    int id;std::size_t nf;Z L,H;
    while(std::cin>>id>>L>>H>>nf) {
        if(L==0||H==0)return 2;
        std::vector<Factor> fs(nf);
        Z absL=1,absH=1;
        for(auto &f:fs) {
            if(!(std::cin>>f.p>>f.a>>f.b)||f.p<2||f.a<0||f.b<0)return 3;
            for(int i=0;i<f.a;++i)absL*=f.p;
            for(int i=0;i<f.b;++i)absH*=f.p;
        }
        if(abs(L)!=absL||abs(H)!=absH)return 4;
        std::sort(fs.begin(),fs.end(),[](auto x,auto y){return x.a+x.b>y.a+y.b;});
        Half halves[2];
        for(auto f:fs) {
            Half &h=halves[halves[0].cost>halves[1].cost];
            h.primes.push_back(f);
            h.cost*=1+f.a+f.b;
        }
        halves[0].build(sgn(L),sgn(H));halves[1].build(1,1);
        V found=0;
        for(const auto &x:halves[0].entries)for(const auto &y:halves[1].entries) {
            unsigned active=filter<0>(x,y,3);
            if(!active)continue;
            Z m=x.m*y.m,n=x.n*y.n,l=x.l*y.l,h=x.h*y.h;
            for(int sign:{1,-1}) {
                if(!(active & (sign==1?1:2)))continue;
                Z z=(h+sign*l)*(sign*m-n);
                if(z>0 && mpz_perfect_square_p(z.get_mpz_t())) {
                    ++found;
                    std::cout<<id<<' '<<sign*m<<' '<<n<<'\n';
                }
            }
        }
        std::cerr<<id<<' '<<halves[0].cost*halves[1].cost<<' '<<found<<'\n';
    }
    return std::cin.eof()?0:5;
}
