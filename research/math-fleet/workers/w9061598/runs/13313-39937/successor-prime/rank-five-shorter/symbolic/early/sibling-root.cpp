#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Z = mpz_class;

Z power(const Z& a, unsigned e) {
    Z value;
    mpz_pow_ui(value.get_mpz_t(), a.get_mpz_t(), e);
    return value;
}

struct Counts {
    uint64_t brackets = 0, congruent = 0, in_range = 0, divides = 0;
};

void smooth_powers(const Z& cur, size_t i, const Z& cap, std::vector<Z>& terms) {
    static const std::array<Z,4> marks = {13313,39937,Z("1238926361552897"),
        Z("93461639715357977769163558199606896584051237541638188580280321")};
    if (i == marks.size()) {
        terms.push_back(cur);
        return;
    }
    for (Z t=cur; t<=cap; t*=marks[i]) smooth_powers(t,i+1,cap,terms);
}

Counts compute(int rank, unsigned j, unsigned m, const Z& klo, const Z& khi,
               const std::vector<Z>& subsets, unsigned base) {
    const Z rlo=13313+39936*klo, rhi=13313+39936*khi;
    const Z n=(power(base,64)+1)/2, coeff=4*j*m;
    const Z C=(power(2,3328)+1)/((power(2,256)+1)*13313*39937);
    const Z cap=n/(coeff*power(rlo-1,2));
    std::vector<Z> terms;
    smooth_powers(1,0,cap,terms);
    std::sort(terms.begin(),terms.end());
    Counts out;
    for (unsigned d=2;;++d) {
        const Z hi=n/(coeff*power(rlo-1,d));
        if (hi==0) break;
        const Z lo=n/(coeff*power(rhi,d))+1;
        for (const auto& tip:subsets) {
            for (Z t=tip;t<=hi;t*=10321) {
                const Z residue=(j-1)*(m-1)*t;
                if (mpz_fdiv_ui(residue.get_mpz_t(),64)==1) {
                    const Z lower=(lo+t-1)/t, upper=hi/t;
                    const auto begin=std::lower_bound(terms.begin(),terms.end(),lower);
                    const auto end=std::upper_bound(terms.begin(),terms.end(),upper);
                    for (auto it=begin; it!=end; ++it) {
                        ++out.brackets;
                        const Z H=t*(*it), target=n/(coeff*H);
                        Z root;
                        mpz_root(root.get_mpz_t(),target.get_mpz_t(),d);
                        ++root;
                        if (mpz_fdiv_ui(root.get_mpz_t(),39936)!=13313) continue;
                        ++out.congruent;
                        if (root<rlo || root>rhi) continue;
                        ++out.in_range;
                        if (mpz_divisible_p(C.get_mpz_t(),root.get_mpz_t())) ++out.divides;
                    }
                }
                if (rank==5) break;
            }
        }
    }
    return out;
}

int main() {
    unsigned j,m,ntip,profile;
    int rank;
    Z lo,hi;
    while (std::cin>>rank>>profile>>j>>m>>lo>>hi>>ntip) {
        if ((rank!=5 && rank!=6) || j>=m || lo>hi || ntip>20) return 2;
        std::vector<Z> tips{1};
        for (unsigned k=0;k<ntip;k++) {
            Z p;
            if (!(std::cin>>p) || p<=1) return 2;
            const size_t n=tips.size();
            for (size_t i=0;i<n;i++) tips.push_back(tips[i]*p);
        }
        for (unsigned base:{13313u,39937u}) {
            const auto c=compute(rank,j,m,lo,hi,tips,base);
            std::cout<<rank<<' '<<profile<<' '<<j<<' '<<m<<' '<<lo<<' '<<hi<<' '<<base
                <<' '<<c.brackets<<' '<<c.congruent<<' '<<c.in_range<<' '<<c.divides<<'\n';
            if (c.divides) return 1;
        }
    }
}
